// Independent binary first-completion verifier. Search public histories and
// scan intervals backward for the only word that can newly complete a quota.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <vector>

using History = unsigned __int128;
using Key = std::uint64_t;

int ones_in(History bits) {
    return __builtin_popcountll(static_cast<Key>(bits)) + __builtin_popcountll(static_cast<Key>(bits >> 64));
}

int first_set(History bits) {
    Key low = static_cast<Key>(bits);
    return low ? __builtin_ctzll(low) : 64 + __builtin_ctzll(static_cast<Key>(bits >> 64));
}


// Rightmost-first interval selection on the actual prefix. The ith set bit
// represents a matching triple that ends i moves before the current one.
int triple_count(History word, int length, int pattern) {
    if (length < 3) return 0;
    History ends = (History{1} << (length - 2)) - 1;
    for (int offset = 0; offset < 3; ++offset) {
        History digits = word >> offset;
        ends &= ((pattern >> offset) & 1) ? digits : ~digits;
    }
    int count = 0;
    while (ends) {
        int rightmost = first_set(ends);
        ends &= ~(History{7} << rightmost);
        ++count;
    }
    return count;
}

// Write V_p(n) for the disjoint packing of p through move n. On a new
// suffix p it satisfies V_p(n+1)=max(V_p(n),1+V_p(n-2)). Every other
// coordinate is unchanged. Three consecutive columns and the final two
// bits therefore determine all future scores. Each difference between
// adjacent columns consists of at most one increment.
Key triple_signature(History word, int length) {
    std::uint32_t counts = 0;
    for (int p = 0; p < 8; ++p) {
        counts |= static_cast<std::uint32_t>(triple_count(word, length, p)) << (4 * p);
    }
    int last = word & 7;
    int previous = (word >> 1) & 7;
    int last_count = (counts >> (4 * last)) & 15;
    int previous_count = (counts >> (4 * previous)) & 15;
    int last_gain = last_count - triple_count(word >> 1, length - 1, last);
    if (previous == last) previous_count -= last_gain;
    int previous_gain = previous_count - triple_count(word >> 2, length - 2, previous);

    Key key = counts;
    key = (key << 7) | length;
    key = (key << 7) | ones_in(word);
    key = (key << 2) | (word & 3);
    key = (key << 4) | (last_gain ? last : 8);
    return (key << 4) | (previous_gain ? previous : 8);
}

std::size_t cache_slot(Key key, std::size_t size) {
    key ^= key >> 30;
    key *= 0xbf58476d1ce4e5b9ULL;
    key ^= key >> 27;
    key *= 0x94d049bb133111ebULL;
    key ^= key >> 31;
    return key & (size - 1);
}

struct Goal {
    int width;
    int quota;

    bool attained(History bits, int length) const {
        if (length < width * quota) return false;
        if (width == 1) {
            int ones = ones_in(bits);
            return std::max(ones, length - ones) >= quota;
        }
        if (width == 3) return triple_count(bits, length, bits & 7) >= quota;
        const History mask = (History{1} << width) - 1;
        const History target = bits & mask;
        int copies = 0;
        while (length >= width) {
            if ((bits & mask) == target) {
                if (++copies == quota) return true;
                bits >>= width;
                length -= width;
            } else {
                bits >>= 1;
                --length;
            }
        }
        return false;
    }
};

struct Query {
    Goal a, b;
    int a_turn_parity, horizon;
    bool allow_tie;
    std::vector<Key> cache{};

    bool from(History word, int length) {
        bool a_goal = a.attained(word, length);
        bool b_goal = b.attained(word, length);
        if (a_goal || b_goal) return a_goal && (allow_tie || !b_goal);
        if (length == horizon) return false;
        bool store = !cache.empty() && length >= 8 && length % 3 == 0;
        Key key = 0;
        std::size_t slot = 0;
        if (store) {
            key = triple_signature(word, length);
            slot = cache_slot(key, cache.size());
            Key entry = cache[slot];
            if ((entry & 2) && (entry >> 2) == key) return (entry & 1) != 0;
        }
        bool a_turn = length % 2 == a_turn_parity;
        int majority = 2 * ones_in(word) > length;
        int first = a_turn ? majority : 1 - majority;
        bool outcome = from((word << 1) | first, length + 1);
        if (outcome != a_turn) outcome = from((word << 1) | (1 - first), length + 1);
        if (store) cache[slot] = (key << 2) | 2 | outcome;
        return outcome;
    }

    // Bit complementation exchanges the two first moves and preserves both goals.
    bool from_empty() { return from(0, 1); }
};

bool reaches_scalar(int b, int starter, int threshold) {
    int a = (threshold + 1) / 2;
    // Symbol pigeonhole makes this a complete game for both utility thresholds.
    Query game{{1, a}, {3, b}, starter, 2 * a - 1, threshold % 2 == 1};
    // The 4-bit packing fields store live counts strictly below b. Cache
    // entries carry their full keys, so eviction only triggers recomputation.
    if (b >= 6 && b <= 15) game.cache.resize(1u << (b >= 11 ? 24 : 21));
    return game.from_empty();
}

int main(int argc, char** argv) {
    if (argc == 6 && std::strcmp(argv[1], "--clock") == 0) {
        int inputs[4]{};
        for (int i = 0; i < 4; ++i) {
            const char* begin = argv[i + 2];
            const char* end = begin + std::strlen(begin);
            auto parsed = std::from_chars(begin, end, inputs[i]);
            if (parsed.ec != std::errc() || parsed.ptr != end || inputs[i] < 1 || inputs[i] > 62)
                return 2;
        }
        for (int starter : {0, 1}) {
            const int deadline = inputs[2 + starter];
            // A 63-bit opponent cannot finish at either tested horizon.
            Query clock{{inputs[0], inputs[1]}, {63, 1}, starter, deadline, false};
            if (!clock.from_empty()) return 1;
            if (deadline > 1) {
                --clock.horizon;
                if (clock.from_empty()) return 1;
            }
            std::cout << inputs[0] << " " << inputs[1] << " "
                      << (starter ? "B" : "A") << " " << deadline << "\n";
        }
        return 0;
    }
    if (argc < 3 || argc % 2 == 0 || (argc - 1) / 2 > 15) {
        std::cerr << "Pass A-start and B-start scalar values for each consecutive triple quota from 1.\n";
        return 2;
    }
    for (int i = 1; i < argc; ++i) {
        int scalar = 0;
        const char* end = argv[i] + std::strlen(argv[i]);
        auto parsed = std::from_chars(argv[i], end, scalar);
        if (parsed.ec != std::errc() || parsed.ptr != end || scalar < 1 || scalar > 124) {
            std::cerr << "Expected a scalar value between 1 and 124 for this 128-bit history verifier.\n";
            return 2;
        }
        int starter = (i - 1) % 2;
        int b = (i + 1) / 2;
        if (!reaches_scalar(b, starter, scalar) || reaches_scalar(b, starter, scalar + 1)) {
            std::cerr << "Incorrect scalar at triple quota " << b << ", starter " << starter << ".\n";
            return 1;
        }
    }
    for (int starter : {0, 1}) {
        int deadline = starter == 0 ? 20 : 19;
        Query standard{{5, 2}, {3, 4}, starter, deadline, false};
        if (!standard.from_empty()) return 1;
        --standard.horizon;
        if (standard.from_empty()) return 1;
    }
    std::cout << "Verified " << argc - 1 << " scalar roots and both standard-race deadlines.\n";
}
