// Standalone exact search for small unrestricted benchmark minima
// (m_2(3)..m_2(10), m_3(5), m_4(4)) in alternating word games.
// Build: c++ -O3 -std=c++17 -pthread verify_finite_closures.cpp -o verify_finite_closures
// Run without arguments for the full search. --skip-n10 omits the length-10 searches.
// --check-s3-sym adds the symmetry-reduced quaternary cross-check.

#include <algorithm>
#include <array>
#include <atomic>
#include <bitset>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <mutex>
#include <set>
#include <stdexcept>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

namespace {

int default_threads() {
    unsigned hw = std::thread::hardware_concurrency();
    if (hw == 0) hw = 4;
    return static_cast<int>(std::min<unsigned>(10u, std::max<unsigned>(1u, hw)));
}

// ============================================================================
// 1. Exact cold-start Aho-Corasick root-rank oracle for arbitrary q >= 2, n >= 2
// ============================================================================
std::pair<int, int> ac_root_ranks(int q, const std::vector<std::string>& fam) {
    int n = static_cast<int>(fam[0].size());
    std::set<std::string> hits(fam.begin(), fam.end());
    std::set<std::string> pref_set;
    for (const auto& w : fam) {
        for (int i = 0; i < n; ++i) pref_set.insert(w.substr(0, i));
    }
    std::vector<std::string> prefixes(pref_set.begin(), pref_set.end());
    std::sort(prefixes.begin(), prefixes.end(), [](const std::string& a, const std::string& b) {
        if (a.size() != b.size()) return a.size() < b.size();
        return a < b;
    });
    int P = static_cast<int>(prefixes.size());
    int goal = P;
    auto find_pref = [&](const std::string& s) -> int {
        for (int i = 0; i < P; ++i) if (prefixes[i] == s) return i;
        return -1;
    };
    std::vector<std::vector<int>> edges(P, std::vector<int>(q, 0));
    for (int i = 0; i < P; ++i) {
        for (int c = 0; c < q; ++c) {
            std::string word = prefixes[i] + static_cast<char>('0' + c);
            if (hits.count(word)) {
                edges[i][c] = goal;
            } else {
                int id = find_pref(word);
                while (id == -1) {
                    word.erase(word.begin());
                    id = find_pref(word);
                }
                edges[i][c] = id;
            }
        }
    }
    std::vector<uint8_t> aw(P + 1, 0), bw(P + 1, 0);
    aw[goal] = 1;
    bw[goal] = 1;
    int dist = 0, ra = -1, rb = -1;
    while (true) {
        std::vector<uint8_t> naw = aw, nbw = bw;
        for (int i = 0; i < P; ++i) {
            bool any_b = false, all_a = true;
            for (int c = 0; c < q; ++c) {
                int v = edges[i][c];
                if (bw[v]) any_b = true;
                if (!aw[v]) all_a = false;
            }
            if (any_b) naw[i] = 1;
            if (all_a) nbw[i] = 1;
        }
        ++dist;
        if (ra == -1 && naw[0]) ra = dist;
        if (rb == -1 && nbw[0]) rb = dist;
        if ((ra != -1 && rb != -1) || (naw == aw && nbw == bw)) {
            return {ra, rb};
        }
        aw = std::move(naw);
        bw = std::move(nbw);
    }
}

// State (1 followed by the history bits) retains the full opening history until
// it reaches n-1 letters. Thereafter forget the oldest bit on each move.
std::pair<int, int> binary_suffix_root_ranks(const std::vector<std::string>& family) {
    int length = static_cast<int>(family.front().size());
    int state_count = 1 << length;
    std::vector<bool> target(state_count);
    for (const auto& word : family) target[std::stoi(word, nullptr, 2)] = true;
    std::vector<bool> a(state_count), b(state_count);
    int rank_a = -1, rank_b = -1;
    for (int horizon = 1;; ++horizon) {
        auto next_a = a, next_b = b;
        for (int history = 1; history < state_count; ++history) {
            bool some = false, every = true;
            for (int bit = 0; bit <= 1; ++bit) {
                int child = 2 * history + bit;
                bool hit = child >= state_count && target[child - state_count];
                if (child >= state_count) child = state_count / 2 + child % (state_count / 2);
                some |= hit || b[child];
                every &= hit || a[child];
            }
            next_a[history] = some;
            next_b[history] = every;
        }
        if (rank_a < 0 && next_a[1]) rank_a = horizon;
        if (rank_b < 0 && next_b[1]) rank_b = horizon;
        if ((rank_a >= 0 && rank_b >= 0) || (a == next_a && b == next_b))
            return {rank_a, rank_b};
        a.swap(next_a); b.swap(next_b);
    }
}

void verify_attaining_witnesses() {
    auto check = [](int q, const std::vector<std::string>& fam, int exp_a, int exp_b, const char* label) {
        auto [ra, rb] = ac_root_ranks(q, fam);
        if (q == 2 && binary_suffix_root_ranks(fam) != std::make_pair(ra, rb))
            throw std::runtime_error(std::string("Cold-start suffix and trie rank disagreement for ") + label);
        if (ra != exp_a || rb != exp_b) {
            throw std::runtime_error(std::string("Witness root_ranks mismatch for ") + label +
                                     ": got (" + std::to_string(ra) + "," + std::to_string(rb) + ")");
        }
        std::cout << "  [PASS] Witness " << label << " (|F|=" << fam.size()
                  << "): exact root_ranks = (" << ra << ", " << rb << ")\n";
    };
    check(2, {"01010110", "10010110", "01100110", "10011010", "10101010"}, 25, 24, "q=2, n=8");
    check(2, {"000000000", "000000010", "000100010", "010000010", "010001010", "010101010"},
          23, 24, "q=2, n=9");
    check(2, {"0101010110", "1001010110", "0110010110", "1010010110",
              "1001100110", "1010011010", "1010101010"}, 35, 34, "q=2, n=10 (F_10^*)");
    check(3, {"00000", "00010", "00020", "01010", "01020", "02020"}, 9, 10, "q=3, n=5");
    check(4, {"0110", "0123", "0132", "1010", "1023", "1032", "2332", "3232"}, 15, 14, "q=4, n=4");
}

// ============================================================================
// 2. Single-starter equality audit for n = 8 (|F| = 4) and n = 9 (|F| = 5)
// ============================================================================
template <int Length, int FamilySize>
void verify_single_starter_binary(uint64_t expected_surv, uint64_t expected_canon) {
    static constexpr int vocab = 1 << Length;
    using Mask = std::bitset<vocab>;
    std::set<std::string> distinct;
    for (int period = 1; period <= 4; ++period) {
        for (int code = 0; code < (1 << (2 * period)); ++code) {
            Mask admitted;
            for (int phase = 0; phase < period; ++phase) {
                for (int tape = 0; tape < 32; ++tape) {
                    int trace = 0;
                    for (int j = 0; j < 5; ++j) {
                        int a = (tape >> j) & 1;
                        int mp = (code >> (2 * ((phase + j) % period))) & 3;
                        trace = (trace << 2) | (a << 1) | ((mp >> a) & 1);
                    }
                    for (int shift = 0; shift <= 10 - Length; ++shift)
                        admitted.set((trace >> shift) & (vocab - 1));
                }
            }
            distinct.insert(admitted.to_string());
        }
    }
    std::vector<Mask> ordered, rows;
    for (const auto& s : distinct) ordered.emplace_back(s);
    std::stable_sort(ordered.begin(), ordered.end(),
                     [](const Mask& a, const Mask& b) { return a.count() < b.count(); });
    for (const auto& r : ordered) {
        if (std::none_of(rows.begin(), rows.end(), [&](const Mask& p) { return (p & r) == p; }))
            rows.push_back(r);
    }

    std::array<int, FamilySize> chosen{};
    uint64_t surv = 0, canon = 0, aw = 0, bw = 0, both = 0;

    auto forces_hit_ab = [&]() -> int {
        constexpr int max_nodes = 2 + FamilySize * (Length - 1);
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
                if (!id[prefix]) { id[prefix] = ++nodes; prefixes[nodes] = prefix; }
            }
            terminal[vocab + word] = true;
        }
        for (int u = 1; u <= nodes; ++u) {
            for (int bit = 0; bit < 2; ++bit) {
                int child = 2 * prefixes[u] + bit;
                if (terminal[child]) continue;
                while (!id[child]) {
                    int leading = 1;
                    while (2 * leading <= child) leading *= 2;
                    int nl = leading / 2;
                    child = nl | (child & (nl - 1));
                }
                next[u][bit] = id[child];
            }
        }
        uint64_t a = 1, b = 1;
        while (true) {
            uint64_t na = a, nb = b;
            for (int u = 1; u <= nodes; ++u) {
                int l = next[u][0], r = next[u][1];
                na |= (((b >> l) | (b >> r)) & 1ULL) << u;
                nb |= (((a >> l) & (a >> r)) & 1ULL) << u;
            }
            if (na == a && nb == b) return ((a >> 1) & 1) | (((b >> 1) & 1) << 1);
            a = na; b = nb;
        }
    };

    auto test_leaf = [&]() {
        ++surv;
        auto orig = chosen;
        std::sort(orig.begin(), orig.end());
        std::array<int, FamilySize> comp;
        for (int i = 0; i < FamilySize; ++i) comp[i] = vocab - 1 - orig[FamilySize - 1 - i];
        if (comp < orig) return;
        ++canon;
        int res = forces_hit_ab();
        if (res & 1) ++aw;
        if (res & 2) ++bw;
        if (res == 3) ++both;
    };

    auto complete = [&](auto& self, int depth, int first, const Mask& pool) -> void {
        if (depth == FamilySize) { test_leaf(); return; }
        for (int i = first; i < vocab; ++i) {
            if (!pool[i]) continue;
            chosen[depth] = i;
            self(self, depth + 1, i + 1, pool);
        }
    };

    auto search = [&](auto& self, int depth, Mask pool, const std::vector<int>& unmet) -> void {
        if (unmet.empty()) { complete(complete, depth, 0, pool); return; }
        if (depth == FamilySize - 1) {
            for (int i : unmet) pool &= rows[i];
            complete(complete, depth, 0, pool);
            return;
        }
        Mask critical;
        size_t smallest = vocab + 1;
        for (int i : unmet) {
            auto opts = pool & rows[i];
            auto c = opts.count();
            if (!c) return;
            if (c < smallest) { smallest = c; critical = opts; if (c == 1) break; }
        }
        for (int w = 0; w < vocab; ++w) {
            if (!critical[w]) continue;
            pool.reset(w);
            chosen[depth] = w;
            std::vector<int> rem;
            for (int i : unmet) if (!rows[i][w]) rem.push_back(i);
            self(self, depth + 1, pool, rem);
        }
    };

    std::vector<int> unmet(rows.size());
    for (size_t i = 0; i < rows.size(); ++i) unmet[i] = static_cast<int>(i);
    Mask all;
    all.set();
    search(search, 0, all, unmet);
    if (surv != expected_surv || canon != expected_canon || aw != 0 || bw != 0 || both != 0) {
        throw std::runtime_error("Single-starter binary check failed at n=" + std::to_string(Length));
    }
    std::cout << "  [PASS] Binary n=" << Length << ", |F|=" << FamilySize
              << " (single-starter equality): rows=" << rows.size()
              << ", surv=" << surv << ", canon=" << canon
              << ", A_wins=0, B_wins=0, both_wins=0\n";
}

// ============================================================================
// 3. Exact m_3(5) = 6 (full C(243, 5) = 6,774,333,588 exhaustion)
// ============================================================================
bool suffix_wins_q3n5(const std::bitset<243>& hits) {
    // Exact 81-state suffix arena on {0,1,2}^4.
    std::array<uint8_t, 81> a{}, b{};
    while (true) {
        std::array<uint8_t, 81> na{}, nb{};
        for (int s = 0; s < 81; ++s) {
            int base = s * 3;
            bool any_b = false, all_a = true;
            for (int c = 0; c < 3; ++c) {
                int w = base + c;
                int ns = w % 81;
                if (hits[w] || b[ns]) any_b = true;
                if (!(hits[w] || a[ns])) all_a = false;
            }
            na[s] = any_b ? 1 : 0;
            nb[s] = all_a ? 1 : 0;
        }
        if (na == a && nb == b) {
            for (int s = 0; s < 81; ++s) if (!a[s] || !b[s]) return false;
            return true;
        }
        a = na; b = nb;
    }
}

void verify_m3_5() {
    auto t0 = std::chrono::steady_clock::now();
    constexpr int VOCAB = 243;
    using Mask = std::bitset<VOCAB>;

    std::vector<std::array<int, 3>> maps;
    for (int a = 0; a < 3; ++a)
        for (int b = 0; b < 3; ++b)
            for (int c = 0; c < 3; ++c) maps.push_back({a, b, c});

    std::set<std::string> distinct;
    for (int period = 1; period <= 3; ++period) {
        int total = (period == 1) ? 27 : (period == 2 ? 729 : 19683);
        for (int code = 0; code < total; ++code) {
            int sch[3], tmp = code;
            for (int i = 0; i < period; ++i) { sch[i] = tmp % 27; tmp /= 27; }
            bool min_r = true;
            for (int sh = 1; sh < period && min_r; ++sh) {
                for (int i = 0; i < period; ++i) {
                    int x = sch[i], y = sch[(i + sh) % period];
                    if (y < x) { min_r = false; break; }
                    if (y > x) break;
                }
            }
            if (!min_r) continue;
            Mask admitted;
            for (int ph = 0; ph < period; ++ph) {
                for (int tape = 0; tape < 27; ++tape) {
                    int t = tape, trace = 0;
                    for (int j = 0; j < 3; ++j) {
                        int a = t % 3; t /= 3;
                        int b = maps[sch[(ph + j) % period]][a];
                        trace = (trace * 3 + a) * 3 + b;
                    }
                    admitted.set(trace % VOCAB);
                    admitted.set((trace / 3) % VOCAB);
                }
            }
            distinct.insert(admitted.to_string());
        }
    }
    std::vector<Mask> ordered, rows;
    for (const auto& s : distinct) ordered.emplace_back(s);
    std::stable_sort(ordered.begin(), ordered.end(),
                     [](const Mask& a, const Mask& b) { return a.count() < b.count(); });
    for (const auto& r : ordered) {
        if (std::none_of(rows.begin(), rows.end(), [&](const Mask& p) { return (p & r) == p; }))
            rows.push_back(r);
    }
    if (rows.size() != 5382) {
        throw std::runtime_error("Expected 5382 minimal rows at q=3, n=5, got " + std::to_string(rows.size()));
    }

    // Self-certify soundness of ALL 5,382 rows: complement must lose in 81-state suffix arena,
    // and the 6-word witness must hit every row!
    auto enc3 = [](const char* s) {
        int v = 0;
        for (int i = 0; i < 5; ++i) v = v * 3 + (s[i] - '0');
        return v;
    };
    Mask wit_mask;
    for (const char* s : {"00000", "00010", "00020", "01010", "01020", "02020"}) wit_mask.set(enc3(s));
    if (!suffix_wins_q3n5(wit_mask)) throw std::runtime_error("q=3,n=5 witness failed suffix oracle");
    for (const auto& r : rows) {
        if ((r & wit_mask).none()) throw std::runtime_error("q=3,n=5 witness missed a row");
        if (suffix_wins_q3n5(~r)) throw std::runtime_error("q=3,n=5 row complement won!");
    }

    std::vector<int> unmet(rows.size());
    for (size_t i = 0; i < rows.size(); ++i) unmet[i] = static_cast<int>(i);
    Mask all;
    all.set();
    uint64_t surv = 0;

    auto dfs = [&](auto& self, int depth, Mask pool, const std::vector<int>& um) -> void {
        if (um.empty()) {
            // Count any completions (expected 0)
            ++surv;
            return;
        }
        if (depth == 4) {
            Mask cand = pool;
            for (int idx : um) {
                cand &= rows[idx];
                if (cand.none()) return;
            }
            surv += cand.count();
            return;
        }
        size_t best_c = VOCAB + 1;
        Mask crit;
        for (int idx : um) {
            Mask opt = pool & rows[idx];
            size_t cnt = opt.count();
            if (cnt == 0) return;
            if (cnt < best_c) { best_c = cnt; crit = opt; if (cnt == 1) break; }
        }
        for (int w = 0; w < VOCAB; ++w) {
            if (!crit[w]) continue;
            pool.reset(w);
            std::vector<int> rem;
            for (int idx : um) if (!rows[idx][w]) rem.push_back(idx);
            self(self, depth + 1, pool, rem);
        }
    };
    dfs(dfs, 0, all, unmet);
    if (surv != 0) throw std::runtime_error("Unexpected q=3,n=5 size-5 survivor!");
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "  [PASS] Exact m_3(5) = 6 (C(243,5) = 6,774,333,588): "
              << rows.size() << " self-certified rows, 0 survivors, 0 wins (" << dt << "s)\n";
}

// ============================================================================
// 4. Exact m_4(4) = 8 (full C(256, 7) = 13,161,885,792,000 exhaustion)
// ============================================================================
struct Mask256 {
    uint64_t w[4]{0, 0, 0, 0};
    void set(int idx) { w[idx >> 6] |= (1ULL << (idx & 63)); }
    void reset(int idx) { w[idx >> 6] &= ~(1ULL << (idx & 63)); }
    bool test(int idx) const { return (w[idx >> 6] >> (idx & 63)) & 1ULL; }
    int count() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) +
               __builtin_popcountll(w[2]) + __builtin_popcountll(w[3]);
    }
    Mask256 operator&(const Mask256& o) const {
        return {{w[0] & o.w[0], w[1] & o.w[1], w[2] & o.w[2], w[3] & o.w[3]}};
    }
    Mask256 operator~() const { return {{~w[0], ~w[1], ~w[2], ~w[3]}}; }
    bool operator==(const Mask256& o) const {
        return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2] && w[3] == o.w[3];
    }
    bool is_subset_of(const Mask256& o) const {
        return ((w[0] & o.w[0]) == w[0]) && ((w[1] & o.w[1]) == w[1]) &&
               ((w[2] & o.w[2]) == w[2]) && ((w[3] & o.w[3]) == w[3]);
    }
};

struct Mask256Hash {
    size_t operator()(const Mask256& m) const {
        uint64_t h = m.w[0] * 0x9e3779b97f4a7c15ULL;
        h ^= m.w[1] * 0xbf58476d1ce4e5b9ULL;
        h ^= m.w[2] * 0x94d049bb133111ebULL;
        h ^= m.w[3] * 0x517cc1b727220a95ULL;
        return h;
    }
};

// Exact 64-state quaternary suffix arena on {0,1,2,3}^3 (bit-packed in uint64_t).
bool suffix_wins_q4n4(const Mask256& hits) {
    uint64_t a = 0, b = 0;
    while (true) {
        uint64_t na = 0, nb = 0;
        for (int s = 0; s < 64; ++s) {
            int base = s << 2;
            uint64_t hword = (hits.w[base >> 6] >> (base & 63)) & 15ULL;
            int ns0 = base & 63;
            uint64_t b4 = (b >> ns0) & 15ULL;
            uint64_t a4 = (a >> ns0) & 15ULL;
            if ((hword | b4) != 0ULL) na |= (1ULL << s);
            if ((hword | a4) == 15ULL) nb |= (1ULL << s);
        }
        if (na == a && nb == b) return (a == ~0ULL) && (b == ~0ULL);
        a = na; b = nb;
    }
}

// Cold-start Aho-Corasick for q=4, n=4 returning bitmask: bit0=A_wins, bit1=B_wins.
int ac_wins_q4n4_ab(const int* chosen, int ksize) {
    int id[512]{};
    bool terminal[512]{};
    int prefixes[32]{};
    int next_node[32][4]{};
    int nodes = 1;
    prefixes[1] = 1; id[1] = 1;
    for (int idx = 0; idx < ksize; ++idx) {
        int word = chosen[idx];
        int p = 1;
        for (int pos = 3; pos >= 1; --pos) {
            p = 4 * p + ((word >> (2 * pos)) & 3);
            if (!id[p]) { id[p] = ++nodes; prefixes[nodes] = p; }
        }
        terminal[256 + word] = true;
    }
    for (int u = 1; u <= nodes; ++u) {
        for (int sym = 0; sym < 4; ++sym) {
            int child = 4 * prefixes[u] + sym;
            if (terminal[child]) { next_node[u][sym] = 0; continue; }
            while (!id[child]) {
                int lead = 1;
                while (4 * lead <= child) lead *= 4;
                int nl = lead / 4;
                child = nl | (child & (nl - 1));
            }
            next_node[u][sym] = id[child];
        }
    }
    uint32_t a = 1, b = 1;
    while (true) {
        uint32_t na = a, nb = b;
        for (int u = 1; u <= nodes; ++u) {
            bool any_b = false, all_a = true;
            for (int sym = 0; sym < 4; ++sym) {
                int v = next_node[u][sym];
                if ((b >> v) & 1U) any_b = true;
                if (!((a >> v) & 1U)) all_a = false;
            }
            if (any_b) na |= (1U << u);
            if (all_a) nb |= (1U << u);
        }
        if (na == a && nb == b) return ((a >> 1) & 1U) | (((b >> 1) & 1U) << 1);
        a = na; b = nb;
    }
}

void verify_m4_4(bool also_s3_sym) {
    auto t0 = std::chrono::steady_clock::now();
    std::unordered_set<Mask256, Mask256Hash> raw_set;
    // 1. p=1, p=2 unary-reply constraints
    for (int f0 = 0; f0 < 256; ++f0) {
        for (int f1 = f0; f1 < 256; ++f1) {
            int p = (f0 == f1) ? 1 : 2;
            Mask256 m;
            for (int phase = 0; phase < p; ++phase) {
                int r0 = (phase == 0) ? f0 : f1;
                int r1 = (phase == 0) ? f1 : f0;
                int r2 = r0;
                for (int a0 = 0; a0 < 4; ++a0) {
                    int b0 = (r0 >> (2 * a0)) & 3;
                    for (int a1 = 0; a1 < 4; ++a1) {
                        int b1 = (r1 >> (2 * a1)) & 3;
                        for (int a2 = 0; a2 < 4; ++a2) {
                            int b2 = (r2 >> (2 * a2)) & 3;
                            int t = (a0 << 10) | (b0 << 8) | (a1 << 6) | (b1 << 4) | (a2 << 2) | b2;
                            m.set((t >> 4) & 255);
                            m.set((t >> 2) & 255);
                            m.set(t & 255);
                        }
                    }
                }
            }
            raw_set.insert(m);
        }
    }
    // 2. 1-step lookback B-strategies across A-start and all 4 B-starts
    auto add_bfs = [&](auto fn) {
        for (int st = 0; st < 2; ++st) {
            int max_b0 = (st == 1) ? 4 : 1;
            for (int b0 = 0; b0 < max_b0; ++b0) {
                Mask256 m;
                bool vis[2][64][4]{};
                std::vector<std::array<int, 3>> q;
                if (st == 0) { vis[0][0][0] = true; q.push_back({0, 0, 0}); }
                else { vis[0][b0][1] = true; q.push_back({0, b0, 1}); }
                while (!q.empty()) {
                    auto [turn, suf, ln] = q.back(); q.pop_back();
                    if (turn == 0) {
                        for (int a = 0; a < 4; ++a) {
                            if (ln == 3) m.set((suf << 2) | a);
                            int ns = ((suf << 2) | a) & 63, nl = std::min(3, ln + 1);
                            if (!vis[1][ns][nl]) { vis[1][ns][nl] = true; q.push_back({1, ns, nl}); }
                        }
                    } else {
                        int b = fn(suf, ln);
                        if (ln == 3) m.set((suf << 2) | b);
                        int ns = ((suf << 2) | b) & 63, nl = std::min(3, ln + 1);
                        if (!vis[0][ns][nl]) { vis[0][ns][nl] = true; q.push_back({0, ns, nl}); }
                    }
                }
                raw_set.insert(m);
            }
        }
    };
    for (int code = 0; code < 256; ++code) {
        add_bfs([&](int suf, int ln) { int pb = (ln >= 2) ? ((suf >> 2) & 3) : 0; return (code >> (2 * pb)) & 3; });
        add_bfs([&](int suf, int ln) { int pb = (ln >= 2) ? ((suf >> 2) & 3) : 0; return (((code >> (2 * pb)) & 3) + (suf & 3)) & 3; });
        add_bfs([&](int suf, int ln) { int pb = (ln >= 2) ? ((suf >> 2) & 3) : 0; return ((code >> (2 * pb)) & 3) ^ (suf & 3); });
        add_bfs([&](int suf, int ln) { int pa = (ln >= 3) ? ((suf >> 4) & 3) : 0; return (((code >> (2 * pa)) & 3) + (suf & 3)) & 3; });
        add_bfs([&](int suf, int ln) { int pa = (ln >= 3) ? ((suf >> 4) & 3) : 0; return ((code >> (2 * pa)) & 3) ^ (suf & 3); });
    }

    std::vector<Mask256> all_r(raw_set.begin(), raw_set.end());
    std::stable_sort(all_r.begin(), all_r.end(),
                     [](const Mask256& a, const Mask256& b) {
                         if (a.count() != b.count()) return a.count() < b.count();
                         for (int i = 0; i < 4; ++i) if (a.w[i] != b.w[i]) return a.w[i] < b.w[i];
                         return false;
                     });
    std::vector<Mask256> minimal;
    for (const auto& r : all_r) {
        bool red = false;
        for (const auto& p : minimal) if (p.is_subset_of(r)) { red = true; break; }
        if (!red) minimal.push_back(r);
    }
    if (minimal.size() != 32408) {
        throw std::runtime_error("Expected 32408 minimal rows at q=4,n=4, got " + std::to_string(minimal.size()));
    }
    // Canonicalize rows[0] to the unique size-31 constant-0 tape row (containing 0000, stabilized by S_3 on {1,2,3}).
    for (size_t i = 0; i < minimal.size() && minimal[i].count() == 31; ++i) {
        if (minimal[i].test(0)) { std::swap(minimal[0], minimal[i]); break; }
    }

    // Self-certify soundness of ALL 32,408 rows AND verify exact S_4-symmetric rational primal LP*=5!
    auto enc4 = [](const char* s) {
        return ((s[0] - '0') << 6) | ((s[1] - '0') << 4) | ((s[2] - '0') << 2) | (s[3] - '0');
    };
    Mask256 wit_mask;
    int wit_arr[8] = {enc4("0110"), enc4("0123"), enc4("0132"), enc4("1010"),
                      enc4("1023"), enc4("1032"), enc4("2332"), enc4("3232")};
    for (int w : wit_arr) wit_mask.set(w);
    if (!suffix_wins_q4n4(wit_mask) || ac_wins_q4n4_ab(wit_arr, 8) != 3) {
        throw std::runtime_error("q=4,n=4 witness failed dual oracle");
    }
    int primal_num[256]{};
    for (int w = 0; w < 256; ++w) {
        int d[4] = {(w >> 6) & 3, (w >> 4) & 3, (w >> 2) & 3, w & 3};
        int mp[4] = {-1, -1, -1, -1}, nxt = 0, pat = 0;
        for (int i = 0; i < 4; ++i) {
            if (mp[d[i]] == -1) mp[d[i]] = nxt++;
            pat = pat * 4 + mp[d[i]];
        }
        // (0,0,0,1)=1, (0,0,1,0)=4, (0,1,0,0)=16, (0,1,0,1)=17, (0,1,1,2)=22, (0,1,2,2)=26
        if (pat == 1 || pat == 17 || pat == 22 || pat == 26) primal_num[w] = 1;
        else if (pat == 4) primal_num[w] = 5;
        else if (pat == 16) primal_num[w] = 4;
    }
    int primal_sum = 0;
    for (int w = 0; w < 256; ++w) primal_sum += primal_num[w];
    if (primal_sum != 180) throw std::runtime_error("q=4,n=4 primal sum != 180/36");

    int min_primal_load = 1e9;
    for (const auto& r : minimal) {
        if ((r & wit_mask).count() == 0) throw std::runtime_error("q=4,n=4 witness missed row");
        if (suffix_wins_q4n4(~r)) throw std::runtime_error("q=4,n=4 row complement won!");
        int load = 0;
        for (int blk = 0; blk < 4; ++blk) {
            uint64_t m = r.w[blk];
            while (m) {
                int b = __builtin_ctzll(m); m &= m - 1;
                load += primal_num[(blk << 6) + b];
            }
        }
        if (load < min_primal_load) min_primal_load = load;
    }
    if (min_primal_load < 36) throw std::runtime_error("q=4,n=4 primal violated a constraint");

    // Exhaustive size-7 hitting-set search (with S_3 symmetry on rows[0], and optionally unsymmetrized).
    constexpr int R = 1024;
    constexpr int W64 = R / 64;
    std::vector<Mask256> rows(minimal.begin(), minimal.begin() + R);
    std::vector<std::array<uint64_t, W64>> word_rows(256);
    for (int w = 0; w < 256; ++w) word_rows[w].fill(0);
    for (int i = 0; i < R; ++i)
        for (int w = 0; w < 256; ++w)
            if (rows[i].test(w)) word_rows[w][i >> 6] |= (1ULL << (i & 63));

    std::array<uint64_t, W64> all_unmet{};
    for (int i = 0; i < R; ++i) all_unmet[i >> 6] |= (1ULL << (i & 63));

    auto run_search = [&](bool use_s3_sym, const char* tag) {
        auto ts = std::chrono::steady_clock::now();
        // Verify rows[0] is S_3-invariant when using S_3 symmetry!
        // Find which symbol c0 is fixed by the S_3 stabilizer of rows[0] (constant-c0 tape row of size 31).
        std::vector<int> r0_words;
        for (int w = 0; w < 256; ++w) if (rows[0].test(w)) r0_words.push_back(w);
        int fixed_sym = -1;
        if (use_s3_sym) {
            for (int c0 = 0; c0 < 4; ++c0) {
                std::vector<int> others;
                for (int x = 0; x < 4; ++x) if (x != c0) others.push_back(x);
                bool inv = true;
                do {
                    std::array<int, 4> p{};
                    p[c0] = c0;
                    std::vector<int> orig_others;
                    for (int x = 0; x < 4; ++x) if (x != c0) orig_others.push_back(x);
                    for (int i = 0; i < 3; ++i) p[orig_others[i]] = others[i];
                    for (int w : r0_words) {
                        int nw = (p[(w >> 6) & 3] << 6) | (p[(w >> 4) & 3] << 4) |
                                 (p[(w >> 2) & 3] << 2) | p[w & 3];
                        if (!rows[0].test(nw)) { inv = false; break; }
                    }
                    if (!inv) break;
                } while (std::next_permutation(others.begin(), others.end()));
                if (inv) { fixed_sym = c0; break; }
            }
            if (fixed_sym == -1) throw std::runtime_error("rows[0] lacked S_3 stabilizer");
        }

        std::vector<std::vector<int>> orbits;
        if (use_s3_sym) {
            bool seen[256]{};
            std::vector<int> orig_others;
            for (int x = 0; x < 4; ++x) if (x != fixed_sym) orig_others.push_back(x);
            for (int w : r0_words) {
                if (seen[w]) continue;
                std::vector<int> orb;
                std::vector<int> perm_others = orig_others;
                do {
                    std::array<int, 4> p{};
                    p[fixed_sym] = fixed_sym;
                    for (int i = 0; i < 3; ++i) p[orig_others[i]] = perm_others[i];
                    int nw = (p[(w >> 6) & 3] << 6) | (p[(w >> 4) & 3] << 4) |
                             (p[(w >> 2) & 3] << 2) | p[w & 3];
                    if (!seen[nw]) { seen[nw] = true; orb.push_back(nw); }
                } while (std::next_permutation(perm_others.begin(), perm_others.end()));
                std::sort(orb.begin(), orb.end());
                orbits.push_back(std::move(orb));
            }
        } else {
            for (int w : r0_words) orbits.push_back({w});
        }

        struct Task { int c0, c1; Mask256 pool; std::array<uint64_t, W64> unmet; };
        std::vector<Task> tasks;
        Mask256 base_pool;
        for (int i = 0; i < 4; ++i) base_pool.w[i] = ~0ULL;
        for (const auto& orb : orbits) {
            int w0 = orb[0];
            Mask256 p0 = base_pool;
            p0.reset(w0);
            std::array<uint64_t, W64> u0;
            for (int k = 0; k < W64; ++k) u0[k] = all_unmet[k] & ~word_rows[w0][k];
            int best_cnt = 257;
            Mask256 best_opt;
            for (int k = 0; k < W64; ++k) {
                uint64_t m = u0[k];
                while (m) {
                    int bit = __builtin_ctzll(m); m &= m - 1;
                    Mask256 opt = p0 & rows[(k << 6) + bit];
                    int cnt = opt.count();
                    if (cnt < best_cnt) { best_cnt = cnt; best_opt = opt; if (cnt == 1) goto fb1; }
                }
            }
            fb1:;
            for (int w1 = 0; w1 < 256; ++w1) {
                if (!best_opt.test(w1)) continue;
                p0.reset(w1);
                std::array<uint64_t, W64> u1;
                for (int k = 0; k < W64; ++k) u1[k] = u0[k] & ~word_rows[w1][k];
                tasks.push_back({w0, w1, p0, u1});
            }
            for (int w : orb) base_pool.reset(w);
        }

        std::atomic<size_t> next_t{0};
        std::atomic<uint64_t> tot_surv{0}, tot_aw{0}, tot_bw{0}, tot_both{0};
        auto worker = [&]() {
            int chosen[7];
            uint64_t l_surv = 0, l_aw = 0, l_bw = 0, l_both = 0;
            auto check_leaf = [&]() {
                for (size_t i = R; i < minimal.size(); ++i) {
                    bool hit = false;
                    for (int j = 0; j < 7; ++j) if (minimal[i].test(chosen[j])) { hit = true; break; }
                    if (!hit) return;
                }
                ++l_surv;
                int ab = ac_wins_q4n4_ab(chosen, 7);
                Mask256 fmask;
                for (int j = 0; j < 7; ++j) fmask.set(chosen[j]);
                bool sw = suffix_wins_q4n4(fmask);
                if (sw != (ab == 3)) throw std::runtime_error("q=4,n=4 AC vs suffix oracle disagreement!");
                if (ab & 1) ++l_aw;
                if (ab & 2) ++l_bw;
                if (ab == 3) ++l_both;
            };
            auto complete = [&](auto& self, int d, int first, const Mask256& pool) -> void {
                if (d == 7) { check_leaf(); return; }
                for (int w = first; w < 256; ++w) {
                    if (!pool.test(w)) continue;
                    chosen[d] = w;
                    self(self, d + 1, w + 1, pool);
                }
            };
            auto dfs = [&](auto& self, int d, Mask256 pool, const std::array<uint64_t, W64>& unmet) -> void {
                bool any = false;
                for (int k = 0; k < W64; ++k) if (unmet[k]) { any = true; break; }
                if (!any) { complete(complete, d, 0, pool); return; }
                if (d == 6) {
                    Mask256 rem = pool;
                    for (int k = 0; k < W64; ++k) {
                        uint64_t m = unmet[k];
                        while (m) {
                            int bit = __builtin_ctzll(m); m &= m - 1;
                            rem = rem & rows[(k << 6) + bit];
                        }
                    }
                    for (int blk = 0; blk < 4; ++blk) {
                        uint64_t m = rem.w[blk];
                        while (m) {
                            int bit = __builtin_ctzll(m); m &= m - 1;
                            chosen[6] = (blk << 6) + bit;
                            check_leaf();
                        }
                    }
                    return;
                }
                int best_cnt = 257;
                Mask256 best_opt;
                for (int k = 0; k < W64; ++k) {
                    uint64_t m = unmet[k];
                    while (m) {
                        int bit = __builtin_ctzll(m); m &= m - 1;
                        Mask256 opt = pool & rows[(k << 6) + bit];
                        int cnt = opt.count();
                        if (cnt == 0) return;
                        if (cnt < best_cnt) { best_cnt = cnt; best_opt = opt; if (cnt == 1) goto fm; }
                    }
                }
                fm:;
                for (int blk = 0; blk < 4; ++blk) {
                    uint64_t m = best_opt.w[blk];
                    while (m) {
                        int bit = __builtin_ctzll(m); m &= m - 1;
                        int w = (blk << 6) + bit;
                        pool.reset(w);
                        chosen[d] = w;
                        std::array<uint64_t, W64> nu;
                        for (int k = 0; k < W64; ++k) nu[k] = unmet[k] & ~word_rows[w][k];
                        self(self, d + 1, pool, nu);
                    }
                }
            };
            while (true) {
                size_t idx = next_t.fetch_add(1);
                if (idx >= tasks.size()) break;
                chosen[0] = tasks[idx].c0;
                chosen[1] = tasks[idx].c1;
                dfs(dfs, 2, tasks[idx].pool, tasks[idx].unmet);
            }
            tot_surv += l_surv; tot_aw += l_aw; tot_bw += l_bw; tot_both += l_both;
        };
        int nt = default_threads();
        std::vector<std::thread> threads;
        for (int i = 0; i < nt; ++i) threads.emplace_back(worker);
        for (auto& th : threads) th.join();
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - ts).count();
        if (tot_aw.load() != 0 || tot_bw.load() != 0 || tot_both.load() != 0) {
            throw std::runtime_error("Found unexpected q=4,n=4 size-7 winner!");
        }
        uint64_t exp_s = use_s3_sym ? 982 : 2280;
        if (tot_surv.load() != exp_s) {
            throw std::runtime_error(std::string("q=4,n=4 survivor count mismatch: got ") +
                                     std::to_string(tot_surv.load()) + " expected " + std::to_string(exp_s));
        }
        std::cout << "  [PASS] Exact m_4(4) = 8 [" << tag << "] (C(256,7) = 13,161,885,792,000): "
                  << minimal.size() << " self-certified rows (LP*<=5 primal min load "
                  << min_primal_load << "/36), surv=" << tot_surv.load()
                  << ", dual AC+suffix A/B/both wins = 0/0/0 (" << dt << "s)\n";
    };

    run_search(false, "unsymmetrized");
    if (also_s3_sym) run_search(true, "S_3-sym");
    (void)t0;
}

// ============================================================================
// 5. Exact m_2(10) = 7 (full C(1024, 6) = 1,577,953,087,760,896 exhaustion)
//    via self-generated 452 minimal (p<=5 + 2-state + ctx3) rows + dual AC & 512-bit suffix oracles!
// ============================================================================
struct Mask1024 {
    uint64_t w[16]{};
    void set(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
    void reset(int b) { w[b >> 6] &= ~(1ULL << (b & 63)); }
    bool test(int b) const { return (w[b >> 6] >> (b & 63)) & 1ULL; }
    void set_all() { for (int i = 0; i < 16; ++i) w[i] = ~0ULL; }
    int count() const {
        int s = 0; for (int i = 0; i < 16; ++i) s += __builtin_popcountll(w[i]); return s;
    }
    int count_and(const Mask1024& o) const {
        int s = 0; for (int i = 0; i < 16; ++i) s += __builtin_popcountll(w[i] & o.w[i]); return s;
    }
    Mask1024 operator&(const Mask1024& o) const {
        Mask1024 r; for (int i = 0; i < 16; ++i) r.w[i] = w[i] & o.w[i]; return r;
    }
    Mask1024 operator~() const {
        Mask1024 r; for (int i = 0; i < 16; ++i) r.w[i] = ~w[i]; return r;
    }
    bool is_subset_of(const Mask1024& o) const {
        for (int i = 0; i < 16; ++i) if ((w[i] & o.w[i]) != w[i]) return false;
        return true;
    }
    bool operator<(const Mask1024& o) const {
        for (int i = 0; i < 16; ++i) if (w[i] != o.w[i]) return w[i] < o.w[i];
        return false;
    }
};

struct RowSet512 {
    uint64_t w[8]{};
    void set(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
    int count() const {
        int s = 0; for (int i = 0; i < 8; ++i) s += __builtin_popcountll(w[i]); return s;
    }
    int count_and(const RowSet512& o) const {
        int s = 0; for (int i = 0; i < 8; ++i) s += __builtin_popcountll(w[i] & o.w[i]); return s;
    }
    RowSet512 and_not(const RowSet512& o) const {
        RowSet512 r; for (int i = 0; i < 8; ++i) r.w[i] = w[i] & ~o.w[i]; return r;
    }
};

// Independent Oracle 1: 512-bit packed SWAR suffix arena for binary n = 10.
static inline uint64_t pack_even_bits(uint64_t x) {
    x &= 0x5555555555555555ULL;
    x = (x | (x >> 1)) & 0x3333333333333333ULL;
    x = (x | (x >> 2)) & 0x0F0F0F0F0F0F0F0FULL;
    x = (x | (x >> 4)) & 0x00FF00FF00FF00FFULL;
    x = (x | (x >> 8)) & 0x0000FFFF0000FFFFULL;
    x = (x | (x >> 16)) & 0x00000000FFFFFFFFULL;
    return x;
}

bool suffix_wins_n10(const Mask1024& hits) {
    uint64_t a[8]{}, b[8]{};
    while (true) {
        uint64_t na[8], nb[8];
        bool changed = false;
        for (int k = 0; k < 8; ++k) {
            int ck = (k < 4) ? (2 * k) : (2 * (k - 4));
            uint64_t gb0 = b[ck] | hits.w[2 * k];
            uint64_t gb1 = b[ck + 1] | hits.w[2 * k + 1];
            na[k] = pack_even_bits(gb0 | (gb0 >> 1)) | (pack_even_bits(gb1 | (gb1 >> 1)) << 32);

            uint64_t ga0 = a[ck] | hits.w[2 * k];
            uint64_t ga1 = a[ck + 1] | hits.w[2 * k + 1];
            nb[k] = pack_even_bits(ga0 & (ga0 >> 1)) | (pack_even_bits(ga1 & (ga1 >> 1)) << 32);

            if (na[k] != a[k] || nb[k] != b[k]) changed = true;
        }
        if (!changed) {
            for (int k = 0; k < 8; ++k) if (a[k] != ~0ULL || b[k] != ~0ULL) return false;
            return true;
        }
        std::memcpy(a, na, sizeof(a));
        std::memcpy(b, nb, sizeof(b));
    }
}

// Independent Oracle 2: Cold-start Aho-Corasick prefix trie for binary n = 10, |F| = 6.
// Returns bit0 = A_start wins, bit1 = B_start wins.
int ac_wins_n10_ab(const std::array<int, 6>& chosen) {
    constexpr int Length = 10, vocab = 1024, max_nodes = 2 + 6 * 9;
    std::array<int, 2 * vocab> id{};
    std::array<bool, 2 * vocab> terminal{};
    std::array<int, max_nodes> prefixes{};
    std::array<std::array<int, 2>, max_nodes> next{};
    int nodes = 1;
    prefixes[1] = 1; id[1] = 1;
    for (int word : chosen) {
        int prefix = 1;
        for (int pos = Length - 1; pos >= 1; --pos) {
            prefix = 2 * prefix + ((word >> pos) & 1);
            if (!id[prefix]) { id[prefix] = ++nodes; prefixes[nodes] = prefix; }
        }
        terminal[vocab + word] = true;
    }
    for (int u = 1; u <= nodes; ++u) {
        for (int bit = 0; bit < 2; ++bit) {
            int child = 2 * prefixes[u] + bit;
            if (terminal[child]) continue;
            while (!id[child]) {
                int leading = 1;
                while (2 * leading <= child) leading *= 2;
                int nl = leading / 2;
                child = nl | (child & (nl - 1));
            }
            next[u][bit] = id[child];
        }
    }
    uint64_t a = 1, b = 1;
    while (true) {
        uint64_t na = a, nb = b;
        for (int u = 1; u <= nodes; ++u) {
            int l = next[u][0], r = next[u][1];
            na |= (((b >> l) | (b >> r)) & 1ULL) << u;
            nb |= (((a >> l) & (a >> r)) & 1ULL) << u;
        }
        if (na == a && nb == b) return static_cast<int>(((a >> 1) & 1ULL) | (((b >> 1) & 1ULL) << 1));
        a = na; b = nb;
    }
}

int necklace_code_2bit(int code, int p) {
    int best = code, mask = (1 << (2 * p)) - 1;
    for (int i = 1; i < p; ++i) {
        int rot = ((code >> (2 * i)) | (code << (2 * (p - i)))) & mask;
        if (rot < best) best = rot;
    }
    return best;
}

void add_periodic_rows(std::set<Mask1024>& distinct) {
    // 1. Periodic unary-reply B-schedules p <= 5
    for (int period = 1; period <= 5; ++period) {
        for (int code = 0; code < (1 << (2 * period)); ++code) {
            if (code != necklace_code_2bit(code, period)) continue;
            Mask1024 admitted;
            for (int phase = 0; phase < period; ++phase) {
                for (int tape = 0; tape < 64; ++tape) {
                    int trace = 0;
                    for (int j = 0; j < 6; ++j) {
                        int a = (tape >> j) & 1;
                        int mp = (code >> (2 * ((phase + j) % period))) & 3;
                        trace = (trace << 2) | (a << 1) | ((mp >> a) & 1);
                    }
                    for (int sh = 0; sh <= 2; ++sh) admitted.set((trace >> sh) & 1023);
                }
            }
            distinct.insert(admitted);
        }
    }
}

void add_mealy_rows(std::set<Mask1024>& distinct) {
    // 2. All 256 2-state Mealy B-transducers
    for (int tbl = 0; tbl < 256; ++tbl) {
        int reach = 1;
        while (true) {
            int nxt = reach;
            for (int s = 0; s < 2; ++s) if (reach & (1 << s))
                for (int a = 0; a < 2; ++a) nxt |= (1 << (((tbl >> (2 * (2 * s + a))) & 3) & 1));
            if (nxt == reach) break;
            reach = nxt;
        }
        Mask1024 admitted;
        for (int s0 = 0; s0 < 2; ++s0) if (reach & (1 << s0)) {
            for (int tape = 0; tape < 64; ++tape) {
                int s = s0, trace = 0;
                for (int j = 0; j < 6; ++j) {
                    int a = (tape >> j) & 1;
                    int val = (tbl >> (2 * (2 * s + a))) & 3;
                    s = val & 1;
                    trace = (trace << 2) | (a << 1) | ((val >> 1) & 1);
                }
                for (int sh = 0; sh <= 2; ++sh) admitted.set((trace >> sh) & 1023);
            }
        }
        distinct.insert(admitted);
    }
}

// context_bits includes the current A letter. Before the first round, the
// preceding bits are zero. Enumerate all reachable histories at round boundaries.
void add_suffix_rule_rows(std::set<Mask1024>& distinct, int context_bits) {
    int states = 1 << (context_bits - 1);
    int rule_count = 1 << (2 * states);
    for (int rule = 0; rule < rule_count; ++rule) {
        auto advance = [&](int state, int a) {
            int b = (rule >> (2 * state + a)) & 1;
            return (4 * state + 2 * a + b) % states;
        };
        int reachable = 1, previous = 0;
        while (previous != reachable) {
            previous = reachable;
            for (int state = 0; state < states; ++state) if ((previous >> state) & 1)
                for (int a = 0; a <= 1; ++a) reachable |= 1 << advance(state, a);
        }
        Mask1024 admitted;
        for (int start = 0; start < states; ++start) if ((reachable >> start) & 1) {
            for (int tape = 0; tape < 64; ++tape) {
                int state = start, trace = 0;
                for (int j = 0; j < 6; ++j) {
                    int a = (tape >> j) & 1;
                    state = advance(state, a);
                    trace = (trace << 2) | (2 * a) | (state & 1);
                }
                for (int shift = 0; shift <= 2; ++shift) admitted.set((trace >> shift) & 1023);
            }
        }
        distinct.insert(admitted);
    }
}

std::vector<Mask1024> minimal_rows(const std::set<Mask1024>& distinct) {
    std::vector<Mask1024> ordered(distinct.begin(), distinct.end());
    std::stable_sort(ordered.begin(), ordered.end(),
                     [](const Mask1024& a, const Mask1024& b) { return a.count() < b.count(); });
    std::vector<Mask1024> rows;
    for (const auto& r : ordered) {
        if (std::none_of(rows.begin(), rows.end(), [&](const Mask1024& p) { return p.is_subset_of(r); }))
            rows.push_back(r);
    }
    return rows;
}

void check_n10_rows(const std::vector<Mask1024>& rows) {
    auto enc10 = [](const char* s) {
        int v = 0;
        for (int i = 0; i < 10; ++i) v = (v << 1) | (s[i] - '0');
        return v;
    };
    Mask1024 wit_mask;
    for (const char* s : {"0101010110", "1001010110", "0110010110", "1010010110",
                          "1001100110", "1010011010", "1010101010"}) {
        wit_mask.set(enc10(s));
    }
    if (!suffix_wins_n10(wit_mask)) throw std::runtime_error("F_10^* failed 512-bit suffix oracle");
    for (const auto& r : rows) {
        if (r.count_and(wit_mask) == 0) throw std::runtime_error("F_10^* missed a minimal n=10 row");
        if (suffix_wins_n10(~r)) throw std::runtime_error("n=10 constraint row complement won!");
    }

}

using Family6 = std::array<int, 6>;

std::vector<Family6> search_n10(const std::vector<Mask1024>& rows, int expected_rows,
                                int expected_survivors, bool collect_survivors) {
    int R = static_cast<int>(rows.size());
    if (R != expected_rows || R > 512) throw std::runtime_error("Unexpected n=10 search dimensions");
    check_n10_rows(rows);
    std::vector<Family6> survivors;
    std::mutex survivors_mutex;
    std::array<RowSet512, 1024> cols{};
    for (int i = 0; i < R; ++i)
        for (int w = 0; w < 1024; ++w)
            if (rows[i].test(w)) cols[w].set(i);

    RowSet512 init_unmet;
    for (int i = 0; i < R; ++i) init_unmet.set(i);

    std::vector<int> d0_words;
    for (int w = 0; w < 1024; ++w) if (rows[0].test(w)) d0_words.push_back(w);

    std::atomic<size_t> next_task{0};
    std::atomic<uint64_t> tot_leaves{0}, tot_canon{0}, tot_aw{0}, tot_bw{0}, tot_both{0};

    auto worker = [&]() {
        std::array<int, 6> chosen{};
        uint64_t leaves = 0, canon = 0, aw = 0, bw = 0, both = 0;

        auto record_leaf = [&]() {
            ++leaves;
            auto orig = chosen;
            std::sort(orig.begin(), orig.end());
            if (collect_survivors) {
                std::lock_guard<std::mutex> lock(survivors_mutex);
                survivors.push_back(orig);
            }
            std::array<int, 6> comp;
            for (int i = 0; i < 6; ++i) comp[i] = 1023 - orig[5 - i];
            if (comp < orig) return;
            ++canon;
            int ab = ac_wins_n10_ab(orig);
            Mask1024 fm;
            for (int w : orig) fm.set(w);
            bool sw = suffix_wins_n10(fm);
            if (sw != (ab == 3)) throw std::runtime_error("n=10 AC vs 512-bit suffix oracle disagreement!");
            if (ab & 1) ++aw;
            if (ab & 2) ++bw;
            if (ab == 3) ++both;
        };

        auto complete = [&](auto& self, int depth, int first, const Mask1024& pool) -> void {
            if (depth == 6) { record_leaf(); return; }
            for (int b = 0; b < 16; ++b) {
                uint64_t m = pool.w[b];
                while (m) {
                    int bit = __builtin_ctzll(m); m &= m - 1;
                    int w = (b << 6) + bit;
                    if (w < first) continue;
                    chosen[depth] = w;
                    self(self, depth + 1, w + 1, pool);
                }
            }
        };

        auto dfs = [&](auto& self, int depth, Mask1024 pool, const RowSet512& unmet) -> void {
            int num_unmet = unmet.count();
            if (num_unmet == 0) { complete(complete, depth, 0, pool); return; }
            int left = 6 - depth;
            if (left == 1) {
                Mask1024 cand = pool;
                for (int blk = 0; blk < 8; ++blk) {
                    uint64_t um = unmet.w[blk];
                    while (um) {
                        int bit = __builtin_ctzll(um); um &= um - 1;
                        int r = (blk << 6) + bit;
                        for (int b = 0; b < 16; ++b) cand.w[b] &= rows[r].w[b];
                    }
                }
                for (int b = 0; b < 16; ++b) {
                    uint64_t m = cand.w[b];
                    while (m) {
                        int bit = __builtin_ctzll(m); m &= m - 1;
                        chosen[5] = (b << 6) + bit;
                        record_leaf();
                    }
                }
                return;
            }
            int top[6]{};
            if (depth >= 2) {
                for (int b = 0; b < 16; ++b) {
                    uint64_t m = pool.w[b];
                    while (m) {
                        int bit = __builtin_ctzll(m); m &= m - 1;
                        int w = (b << 6) + bit;
                        int c = cols[w].count_and(unmet);
                        if (c > top[left - 1]) {
                            int pos = left - 1;
                            while (pos > 0 && c > top[pos - 1]) { top[pos] = top[pos - 1]; --pos; }
                            top[pos] = c;
                        }
                    }
                }
                int max_sum = 0;
                for (int k = 0; k < left; ++k) max_sum += top[k];
                if (max_sum < num_unmet) return;
            }
            int best_idx = -1, smallest = 1025;
            for (int blk = 0; blk < 8; ++blk) {
                uint64_t um = unmet.w[blk];
                while (um) {
                    int bit = __builtin_ctzll(um); um &= um - 1;
                    int r = (blk << 6) + bit;
                    int c = pool.count_and(rows[r]);
                    if (c == 0) return;
                    if (c < smallest) { smallest = c; best_idx = r; if (c == 1) goto fb; }
                }
            }
            fb:;
            Mask1024 critical = pool & rows[best_idx];
            int rem_bound = 0;
            if (depth >= 2) for (int k = 0; k < left - 1; ++k) rem_bound += top[k];
            for (int b = 0; b < 16; ++b) {
                uint64_t m = critical.w[b];
                while (m) {
                    int bit = __builtin_ctzll(m); m &= m - 1;
                    int w = (b << 6) + bit;
                    pool.reset(w);
                    if (depth >= 2 && cols[w].count_and(unmet) + rem_bound < num_unmet) continue;
                    chosen[depth] = w;
                    self(self, depth + 1, pool, unmet.and_not(cols[w]));
                }
            }
        };

        while (true) {
            size_t idx = next_task.fetch_add(1);
            if (idx >= d0_words.size()) break;
            Mask1024 pool;
            pool.set_all();
            for (size_t j = 0; j <= idx; ++j) pool.reset(d0_words[j]);
            int w0 = d0_words[idx];
            chosen[0] = w0;
            dfs(dfs, 1, pool, init_unmet.and_not(cols[w0]));
        }
        tot_leaves += leaves; tot_canon += canon;
        tot_aw += aw; tot_bw += bw; tot_both += both;
    };

    int nt = default_threads();
    std::vector<std::thread> ts;
    for (int i = 0; i < nt; ++i) ts.emplace_back(worker);
    for (auto& th : ts) th.join();

    if (tot_leaves != static_cast<uint64_t>(expected_survivors) ||
        2 * tot_canon != tot_leaves || tot_aw != 0 || tot_bw != 0 || tot_both != 0)
        throw std::runtime_error("n=10 survivor count or root outcome mismatch");
    std::cout << "  [PASS] n=10: " << R << " constraints; " << tot_leaves
              << " surviving six-word dictionaries (" << tot_canon
              << " complement representatives); no winning root.\n";
    return survivors;
}

void verify_m2_10() {
    std::set<Mask1024> constraints;
    add_periodic_rows(constraints);
    search_n10(minimal_rows(constraints), 292, 1035586, false);
    add_suffix_rule_rows(constraints, 3);
    search_n10(minimal_rows(constraints), 436, 580, false);
    add_mealy_rows(constraints);
    auto survivors = search_n10(minimal_rows(constraints), 452, 286, true);

    // Every full-family transversal survived the previous stage. Check all
    // 286 labeled survivors, including both members of each complement pair.
    add_suffix_rule_rows(constraints, 4);
    auto full_rows = minimal_rows(constraints);
    if (full_rows.size() != 28783 || survivors.size() != 286)
        throw std::runtime_error("Unexpected four-bit exclusion dimensions");
    check_n10_rows(full_rows);
    for (const auto& family : survivors) {
        Mask1024 dictionary;
        for (int word : family) dictionary.set(word);
        if (std::none_of(full_rows.begin(), full_rows.end(), [&](const auto& row) {
            return row.count_and(dictionary) == 0;
        })) throw std::runtime_error("A six-word dictionary survived all four-bit constraints");
    }
    std::cout << "  [PASS] n=10: 28,783 constraints; every previous survivor misses a row. m_2(10)=7.\n";
}

} // namespace

int main(int argc, char** argv) {
    bool skip_n10 = false;
    bool check_s3_sym = false;
    for (int i = 1; i < argc; ++i) {
        std::string arg(argv[i]);
        if (arg == "--skip-n10") skip_n10 = true;
        else if (arg == "--check-s3-sym") check_s3_sym = true;
        else throw std::runtime_error("Unknown argument: " + arg);
    }

    auto t0 = std::chrono::steady_clock::now();
    std::cout << "=== 1. Attaining Witnesses (Exact Cold-Start Aho-Corasick Root Ranks) ===\n";
    verify_attaining_witnesses();

    std::cout << "\n=== 2. Exact Single-Starter Equality at n = 8, 9 ===\n";
    verify_single_starter_binary<8, 4>(10776, 5388);
    verify_single_starter_binary<9, 5>(1537726, 768863);

    std::cout << "\n=== 3. Exact Finite Closures: m_3(5) = 6, m_4(4) = 8, m_2(10) = 7 ===\n";
    verify_m3_5();
    verify_m4_4(check_s3_sym);
    if (!skip_n10) {
        verify_m2_10();
    } else {
        std::cout << "  [SKIP] m_2(10) = 7 skipped due to --skip-n10\n";
    }

    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "\nALL FINITE CLOSURE CHECKS PASSED (" << dt << "s total).\n";
    return 0;
}
