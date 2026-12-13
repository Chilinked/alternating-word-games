// Independent prefix-game verifier for the two largest binary exclusions.
// Build with c++ -O3 -std=c++17 independent_check.cpp -o check and run ./check.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

template <int Length, int FamilySize>
class Exclusion {
    static constexpr int vocab = 1 << Length;
    using Mask = std::bitset<vocab>;
    using Dictionary = std::array<int, FamilySize>;
    std::vector<Mask> rows;
    Dictionary chosen{};
    std::uint64_t candidates = 0;
    std::uint64_t exact_games = 0;

    void make_rows() {
        // One round is a free A bit followed by B's deterministic reply. Both
        // start alignments occur inside five rounds of the periodic rule.
        std::set<std::string> distinct;
        for (int period = 1; period <= 4; ++period) {
            for (int code = 0; code < (1 << (2 * period)); ++code) {
                Mask admitted;
                for (int phase = 0; phase < period; ++phase) {
                    for (int tape = 0; tape < 32; ++tape) {
                        int trace = 0;
                        for (int j = 0; j < 5; ++j) {
                            int a = (tape >> j) & 1;
                            int map = (code >> (2 * ((phase + j) % period))) & 3;
                            trace = (trace << 2) | (a << 1) | ((map >> a) & 1);
                        }
                        for (int shift = 0; shift <= 10 - Length; ++shift)
                            admitted.set((trace >> shift) & (vocab - 1));
                    }
                }
                distinct.insert(admitted.to_string());
            }
        }
        std::vector<Mask> ordered;
        for (const auto& bits : distinct) ordered.emplace_back(bits);
        std::stable_sort(ordered.begin(), ordered.end(),
                         [](const Mask& a, const Mask& b) { return a.count() < b.count(); });
        for (const auto& row : ordered) {
            bool redundant = std::any_of(rows.begin(), rows.end(),
                              [&](const Mask& prior) { return (prior & row) == prior; });
            if (!redundant) rows.push_back(row);
        }
    }

    bool forces_hit() const {
        // A leading 1 distinguishes the empty prefix and preserves leading zeroes.
        constexpr int max_nodes = 2 + FamilySize * (Length - 1);
        static_assert(max_nodes < 64);
        std::array<int, 2 * vocab> id{};
        std::array<bool, 2 * vocab> terminal{};
        std::array<int, max_nodes> prefixes{};
        std::array<std::array<int, 2>, max_nodes> next{};
        int nodes = 1;
        prefixes[1] = 1;
        id[1] = 1;
        for (int word : chosen) {
            int prefix = 1;
            for (int pos = Length - 1; pos >= 1; --pos) {
                prefix = 2 * prefix + ((word >> pos) & 1);
                if (!id[prefix]) {
                    id[prefix] = ++nodes;
                    prefixes[nodes] = prefix;
                }
            }
            terminal[vocab + word] = true;
        }
        for (int u = 1; u <= nodes; ++u) {
            for (int bit = 0; bit < 2; ++bit) {
                int child = 2 * prefixes[u] + bit;
                if (terminal[child]) continue;  // Goal is state zero.
                while (!id[child]) {
                    int leading = 1;
                    while (2 * leading <= child) leading *= 2;
                    int new_leading = leading / 2;
                    child = new_leading | (child & (new_leading - 1));
                }
                next[u][bit] = id[child];
            }
        }
        std::uint64_t a = 1, b = 1;  // Only the goal is initially won.
        while (true) {
            auto new_a = a, new_b = b;
            for (int u = 1; u <= nodes; ++u) {
                auto left = next[u][0], right = next[u][1];
                new_a |= (((b >> left) | (b >> right)) & 1) << u;
                new_b |= (((a >> left) & (a >> right)) & 1) << u;
            }
            if (new_a & new_b & 2) return true;  // Both roots at the empty prefix.
            if (new_a == a && new_b == b) return false;
            a = new_a;
            b = new_b;
        }
    }

    void test() {
        ++candidates;
        auto original = chosen;
        std::sort(original.begin(), original.end());
        Dictionary complement;
        for (int i = 0; i < FamilySize; ++i)
            complement[i] = vocab - 1 - original[FamilySize - 1 - i];
        if (complement < original) return;
        ++exact_games;
        if (forces_hit()) {
            for (int w : original) std::cerr << std::bitset<Length>(w) << ' ';
            throw std::runtime_error("Found a forcing dictionary at the excluded size");
        }
    }

    void complete(int depth, int first, const Mask& pool) {
        if (depth == FamilySize) {
            test();
            return;
        }
        for (int i = first; i < vocab; ++i) {
            if (!pool[i]) continue;
            chosen[depth] = i;
            complete(depth + 1, i + 1, pool);
        }
    }

    void search(int depth, Mask pool, const std::vector<int>& unmet) {
        if (unmet.empty()) {
            complete(depth, 0, pool);
            return;
        }
        if (depth == FamilySize - 1) {
            for (int i : unmet) pool &= rows[i];
            complete(depth, 0, pool);
            return;
        }
        Mask critical;
        std::size_t smallest = vocab + 1;
        for (int i : unmet) {
            auto options = pool & rows[i];
            auto count = options.count();
            if (!count) return;
            if (count < smallest) {
                smallest = count;
                critical = options;
            }
        }
        for (int word = 0; word < vocab; ++word) {
            if (!critical[word]) continue;
            pool.reset(word);  // Later branches exclude earlier choices from this row.
            chosen[depth] = word;
            std::vector<int> remaining;
            for (int i : unmet)
                if (!rows[i][word]) remaining.push_back(i);
            search(depth + 1, pool, remaining);
        }
    }

public:
    void run(std::uint64_t expected) {
        make_rows();
        std::vector<int> unmet;
        for (std::size_t i = 0; i < rows.size(); ++i) unmet.push_back(static_cast<int>(i));
        Mask all;
        all.set();
        search(0, all, unmet);
        if (candidates != expected) throw std::runtime_error("Candidate count disagrees");
        std::cout << "length " << Length << ", size " << FamilySize << ", candidates "
                  << candidates << ", exact games after complement " << exact_games
                  << ", both-root wins 0" << std::endl;
    }
};

int main() {
    Exclusion<8, 4>().run(10776);
    Exclusion<9, 5>().run(1537726);
}
