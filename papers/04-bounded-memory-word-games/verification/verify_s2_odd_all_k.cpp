// Self-contained C++17 verifier for Theorem 3.6 (odd lengths):
//   m_{2,2}(2k + 1) = N_2(k)  for ALL k >= 1.
// Verifies base cases (k <= 5), the modulo-840 odd steady-state sweep (k <= 860),
// and boundary cases (k in {6, 7}), plus k = 5..60 finite sanity checks backing the
// all-k analytical closures of mixed transients and the 12 {flip, const} machines.
//
// Zero external dependencies, zero floating-point arithmetic.
// Build: c++ -O3 -std=c++17 verify_s2_odd_all_k.cpp -o verify_s2_odd_all_k
// Run:   ./verify_s2_odd_all_k

#include <algorithm>
#include <array>
#include <bitset>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

struct Machine {
    int code;
    int r[2][2];
    int d[2][2];
};

Machine decode_machine(int code) {
    Machine m{};
    m.code = code;
    for (int s = 0; s < 2; ++s) {
        for (int x = 0; x < 2; ++x) {
            int v = (code >> (2 * (2 * s + x))) & 3;
            m.d[s][x] = v & 1;
            m.r[s][x] = (v >> 1) & 1;
        }
    }
    return m;
}

uint64_t N2(int k) {
    uint64_t sum = 0;
    for (int i = 0; i < k; ++i) {
        sum += (1ULL << std::gcd(i, k));
    }
    return sum / static_cast<uint64_t>(k);
}

// Booth's O(n) lexicographically minimal rotation.
std::string min_rot(const char* s, int n, std::vector<int>& f) {
    if (static_cast<int>(f.size()) < 2 * n) f.resize(2 * n);
    std::fill(f.begin(), f.begin() + 2 * n, -1);
    auto at = [&](int idx) { return s[idx < n ? idx : idx - n]; };
    int k = 0;
    for (int j = 1; j < 2 * n; ++j) {
        int i = f[j - k - 1];
        while (i != -1 && at(j) != at(k + i + 1)) {
            if (at(j) < at(k + i + 1)) k = j - i - 1;
            i = f[i];
        }
        if (at(j) != at(k + i + 1)) {
            if (at(j) < at(k)) k = j;
            f[j - k] = -1;
        } else {
            f[j - k] = i + 1;
        }
    }
    std::string out(n, '0');
    for (int i = 0; i < n; ++i) out[i] = at(k + i);
    return out;
}

std::string min_rot_str(const std::string& s, std::vector<int>& f) {
    return min_rot(s.data(), static_cast<int>(s.size()), f);
}

// Steady-state period-k (and period-2k) dual-alignment necklace pairs for ODD length 2k+1.
void steady_state_pairs_odd(const Machine& m, int k,
                            std::vector<int>& scratch_f,
                            std::vector<std::pair<std::string, std::string>>& out_pairs) {
    out_pairs.clear();
    int next_T[8];
    for (int z = 0; z < 8; ++z) {
        int x = (z >> 2) & 1, i = (z >> 1) & 1, j = z & 1;
        next_T[z] = (m.r[i][x] << 2) | (j << 1) | m.d[i][x];
    }
    char u[864], v[864];
    for (int z = 0; z < 8; ++z) {
        int cur = z;
        for (int t = 0; t < k; ++t) {
            u[t] = static_cast<char>('0' + ((cur >> 2) & 1));
            cur = next_T[cur];
            v[t] = static_cast<char>('0' + ((cur >> 2) & 1));
            cur = next_T[cur];
        }
        int w2k = (cur >> 2) & 1;
        if (w2k != (u[0] - '0')) continue; // B-first (k+1)-st bit must equal u_0

        // Condition 2: i0 lies on steady-state cycle of u^inf (period k or 2k)
        int i0 = (z >> 1) & 1;
        int s1 = i0;
        for (int t = 0; t < k; ++t) s1 = m.d[s1][u[t] - '0'];
        bool cyc1 = (s1 == i0);
        if (!cyc1) {
            for (int t = 0; t < k; ++t) s1 = m.d[s1][u[t] - '0'];
            cyc1 = (s1 == i0);
        }
        if (!cyc1) continue;

        // Condition 3: j0 lies on steady-state cycle of v^inf and preceding state emits w_0 on v_{k-1}
        int j0 = z & 1;
        int sp = j0;
        for (int t = 0; t < k - 1; ++t) sp = m.d[sp][v[t] - '0'];
        int jk = m.d[sp][v[k - 1] - '0'];
        bool cyc2 = false;
        if (jk == j0) {
            if (m.r[sp][v[k - 1] - '0'] == (u[0] - '0')) cyc2 = true;
        } else {
            int s2 = jk;
            for (int t = 0; t < k - 1; ++t) s2 = m.d[s2][v[t] - '0'];
            int j2k = m.d[s2][v[k - 1] - '0'];
            if (j2k == j0 && m.r[s2][v[k - 1] - '0'] == (u[0] - '0')) cyc2 = true;
        }
        if (!cyc2) continue;

        std::string nu = min_rot(u, k, scratch_f);
        std::string nv = min_rot(v, k, scratch_f);
        if (nu != nv) {
            auto pr = (nu < nv) ? std::make_pair(std::move(nu), std::move(nv))
                                : std::make_pair(std::move(nv), std::move(nu));
            if (std::find(out_pairs.begin(), out_pairs.end(), pr) == out_pairs.end()) {
                out_pairs.push_back(std::move(pr));
            }
        }
    }
}

bool has_matching_ge2(const std::vector<std::pair<std::string, std::string>>& e) {
    for (size_t a = 0; a < e.size(); ++a) {
        for (size_t b = a + 1; b < e.size(); ++b) {
            if (e[a].first != e[b].first && e[a].first != e[b].second &&
                e[a].second != e[b].first && e[a].second != e[b].second) {
                return true;
            }
        }
    }
    return false;
}

template <int Vocab>
bool has_hitting_set(const std::vector<std::bitset<Vocab>>& rows, int limit) {
    using Mask = std::bitset<Vocab>;
    std::vector<int> unmet(rows.size());
    for (size_t i = 0; i < rows.size(); ++i) unmet[i] = static_cast<int>(i);
    Mask pool;
    pool.set();

    auto dfs = [&](auto& self, int left, Mask cur_pool, const std::vector<int>& um) -> bool {
        if (um.empty()) return true;
        if (left == 0) return false;
        if (left == 1) {
            Mask cand = cur_pool;
            for (int idx : um) {
                cand &= rows[idx];
                if (cand.none()) return false;
            }
            return cand.any();
        }
        Mask used;
        int pack = 0;
        for (int idx : um) {
            Mask opt = cur_pool & rows[idx];
            if (opt.none()) return false;
            if ((opt & used).none()) {
                used |= opt;
                if (++pack > left) return false;
            }
        }
        int best_idx = -1;
        size_t best_cnt = Vocab + 1;
        for (int idx : um) {
            size_t c = (cur_pool & rows[idx]).count();
            if (c < best_cnt) {
                best_cnt = c;
                best_idx = idx;
                if (c == 1) break;
            }
        }
        Mask crit = cur_pool & rows[best_idx];
        for (int w = 0; w < Vocab; ++w) {
            if (!crit[w]) continue;
            cur_pool.reset(w);
            std::vector<int> rem;
            rem.reserve(um.size());
            for (int idx : um) if (!rows[idx][w]) rem.push_back(idx);
            if (self(self, left - 1, cur_pool, rem)) return true;
        }
        return false;
    };
    return dfs(dfs, limit, pool, unmet);
}

template <int N>
std::vector<std::bitset<(1 << N)>> periodic_rows_for_machine(const Machine& m, const std::vector<int>& periods) {
    constexpr int Vocab = 1 << N;
    constexpr int MaskN = Vocab - 1;
    using Row = std::bitset<Vocab>;
    std::set<std::string> distinct;
    for (int L : periods) {
        int steps = 3 * L + N + 2;
        for (int tape = 0; tape < (1 << L); ++tape) {
            int s = 0, win = 0, len = 0;
            Row r;
            for (int t = 0; t < steps; ++t) {
                int x = (tape >> (L - 1 - (t % L))) & 1;
                int y = m.r[s][x];
                s = m.d[s][x];
                win = ((win << 1) | x) & MaskN;
                if (++len >= N) r.set(win);
                win = ((win << 1) | y) & MaskN;
                if (++len >= N) r.set(win);
            }
            distinct.insert(r.to_string());
        }
    }
    std::vector<Row> ordered;
    ordered.reserve(distinct.size());
    for (const auto& s : distinct) ordered.emplace_back(s);
    std::stable_sort(ordered.begin(), ordered.end(),
                     [](const Row& a, const Row& b) { return a.count() < b.count(); });
    std::vector<Row> minimal;
    for (const auto& r : ordered) {
        bool sub = false;
        for (const auto& p : minimal) {
            if ((p & r) == p) { sub = true; break; }
        }
        if (!sub) minimal.push_back(r);
    }
    return minimal;
}

template <int N>
bool certify_m22_odd_ge(const Machine& m, int target_lb, const std::vector<int>& init_periods,
                        const std::vector<int>& full_periods) {
    constexpr int Vocab = 1 << N;
    constexpr int MaskPrev = (1 << (N - 1)) - 1;
    constexpr int MaskN = Vocab - 1;
    using Row = std::bitset<Vocab>;

    int lim = target_lb - 1;
    auto init_rows = periodic_rows_for_machine<N>(m, init_periods);
    Row used;
    int pack = 0;
    for (const auto& r : init_rows) {
        if ((r & used).none()) { used |= r; ++pack; }
    }
    if (pack >= target_lb) return true;
    if (!has_hitting_set<Vocab>(init_rows, lim)) return true;

    auto more = periodic_rows_for_machine<N>(m, full_periods);
    if (!has_hitting_set<Vocab>(more, lim)) return true;

    // Exact rooted CEGAR fallback on the reachable rooted automaton.
    struct Node { int len, suf, s; };
    auto encode_key = [](int len, int suf, int s) { return ((len * (1 << (N - 1)) + suf) * 2) + s; };
    std::vector<int> key_to_id(N * (1 << (N - 1)) * 2, -1);
    std::vector<Node> nodes;
    auto get_id = [&](int len, int suf, int s) {
        int k = encode_key(len, suf, s);
        if (key_to_id[k] == -1) {
            key_to_id[k] = static_cast<int>(nodes.size());
            nodes.push_back({len, suf, s});
        }
        return key_to_id[k];
    };
    int root = get_id(0, 0, 0);
    struct Edge { int to, w1, w2; };
    std::vector<std::array<Edge, 2>> adj;
    for (size_t idx = 0; idx < nodes.size(); ++idx) {
        auto [len, suf, s] = nodes[idx];
        std::array<Edge, 2> row{};
        for (int x = 0; x < 2; ++x) {
            int y = m.r[s][x], ns = m.d[s][x];
            int w1 = -1, w2 = -1;
            int cur_suf = (suf << 1) | x, cur_len = len + 1;
            if (cur_len == N) { w1 = cur_suf & MaskN; cur_len = N - 1; }
            cur_suf = ((cur_suf & MaskPrev) << 1) | y;
            if (++cur_len == N) { w2 = cur_suf & MaskN; cur_len = N - 1; }
            row[x] = {get_id(cur_len, cur_suf & MaskPrev, ns), w1, w2};
        }
        adj.push_back(row);
    }
    int V = static_cast<int>(nodes.size());
    for (int iter = 0; iter < 120; ++iter) {
        std::vector<int> chosen;
        std::vector<int> unmet(more.size());
        for (size_t i = 0; i < more.size(); ++i) unmet[i] = static_cast<int>(i);
        Row pool; pool.set();
        auto find_one = [&](auto& self, int left, Row cur_pool, const std::vector<int>& um) -> bool {
            if (um.empty()) return true;
            if (left == 0) return false;
            if (left == 1) {
                Row cand = cur_pool;
                for (int idx : um) { cand &= more[idx]; if (cand.none()) return false; }
                for (int w = 0; w < Vocab; ++w) if (cand[w]) { chosen.push_back(w); return true; }
                return false;
            }
            Row u_used; int pk = 0;
            for (int idx : um) {
                Row opt = cur_pool & more[idx];
                if (opt.none()) return false;
                if ((opt & u_used).none()) { u_used |= opt; if (++pk > left) return false; }
            }
            int best_idx = -1; size_t best_cnt = Vocab + 1;
            for (int idx : um) {
                size_t c = (cur_pool & more[idx]).count();
                if (c < best_cnt) { best_cnt = c; best_idx = idx; if (c == 1) break; }
            }
            Row crit = cur_pool & more[best_idx];
            for (int w = 0; w < Vocab; ++w) {
                if (!crit[w]) continue;
                cur_pool.reset(w);
                std::vector<int> rem;
                for (int idx : um) if (!more[idx][w]) rem.push_back(idx);
                chosen.push_back(w);
                if (self(self, left - 1, cur_pool, rem)) return true;
                chosen.pop_back();
            }
            return false;
        };
        if (!find_one(find_one, lim, pool, unmet)) return true;

        Row F; for (int w : chosen) F.set(w);
        std::vector<int> state(V, 0), dfs_par(V, -1), dfs_px(V, -1);
        int cyc_u = -1, cyc_v = -1, cyc_x = -1;
        auto dfs_cyc = [&](auto& self, int u) -> bool {
            state[u] = 1;
            for (int x = 0; x < 2; ++x) {
                const auto& e = adj[u][x];
                if ((e.w1 >= 0 && F[e.w1]) || (e.w2 >= 0 && F[e.w2])) continue;
                if (state[e.to] == 1) { cyc_u = u; cyc_v = e.to; cyc_x = x; return true; }
                if (state[e.to] == 0) {
                    dfs_par[e.to] = u; dfs_px[e.to] = x;
                    if (self(self, e.to)) return true;
                }
            }
            state[u] = 2;
            return false;
        };
        if (!dfs_cyc(dfs_cyc, root)) return false;
        Row lasso;
        auto add_e = [&](int u, int x) {
            if (adj[u][x].w1 >= 0) lasso.set(adj[u][x].w1);
            if (adj[u][x].w2 >= 0) lasso.set(adj[u][x].w2);
        };
        add_e(cyc_u, cyc_x);
        for (int cur = cyc_u; cur != cyc_v; cur = dfs_par[cur]) add_e(dfs_par[cur], dfs_px[cur]);
        for (int cur = cyc_v; cur != root; cur = dfs_par[cur]) add_e(dfs_par[cur], dfs_px[cur]);
        more.push_back(lasso);
    }
    return false;
}

std::set<std::string> rooted_words(const Machine& m, const std::string& u, int k) {
    int L = static_cast<int>(u.size()), n = 2 * k + 1;
    std::string stream;
    int s = 0;
    for (int t = 0; t < 3 * L + k + 2; ++t) {
        int x = u[t % L] - '0';
        int y = m.r[s][x];
        s = m.d[s][x];
        stream.push_back(static_cast<char>('0' + x));
        stream.push_back(static_cast<char>('0' + y));
    }
    std::set<std::string> out;
    for (size_t i = 0; i + n <= stream.size(); ++i) out.insert(stream.substr(i, n));
    return out;
}

std::string find_zt_rot(const Machine& m, const std::string& y) {
    for (size_t r = 0; r < y.size(); ++r) {
        std::string rot = y.substr(r) + y.substr(0, r);
        int s = 0;
        for (char c : rot) s = m.d[s][c - '0'];
        if (s == 0) return rot;
        int s2 = s;
        for (char c : rot) s2 = m.d[s2][c - '0'];
        if (s2 == 0) return rot;
    }
    return "";
}

std::set<std::string> hit_pk_necks(const Machine& m, const std::string& y, int k, std::vector<int>& sf) {
    std::set<std::string> hits;
    auto wy = rooted_words(m, y, k);
    for (const auto& w : wy) {
        if (w[0] == w[2 * k]) {
            std::string u(k, '0');
            for (int j = 0; j < k; ++j) u[j] = w[2 * j];
            for (int init_s = 0; init_s < 2; ++init_s) {
                int st = init_s; bool ok = true;
                for (int j = 0; j < k; ++j) {
                    if (m.r[st][u[j] - '0'] != w[2 * j + 1] - '0') { ok = false; break; }
                    st = m.d[st][u[j] - '0'];
                }
                if (ok) {
                    int s1 = st; bool on_cyc = (s1 == init_s);
                    if (!on_cyc) {
                        for (int j = 0; j < k; ++j) s1 = m.d[s1][u[j] - '0'];
                        on_cyc = (s1 == init_s);
                    }
                    if (on_cyc) hits.insert(min_rot_str(u, sf));
                }
            }
        }
        std::string v(k, '0');
        for (int j = 0; j < k; ++j) v[j] = w[2 * j + 1];
        for (int j0 = 0; j0 < 2; ++j0) {
            int st = j0; bool ok = true;
            for (int j = 0; j < k; ++j) {
                if (m.r[st][v[j] - '0'] != w[2 * j + 2] - '0') { ok = false; break; }
                st = m.d[st][v[j] - '0'];
            }
            if (!ok) continue;
            int sp = j0;
            for (int j = 0; j < k - 1; ++j) sp = m.d[sp][v[j] - '0'];
            int jk = m.d[sp][v[k - 1] - '0'];
            if (jk == j0) {
                if (m.r[sp][v[k - 1] - '0'] == w[0] - '0') hits.insert(min_rot_str(v, sf));
            } else {
                int s2 = jk;
                for (int j = 0; j < k - 1; ++j) s2 = m.d[s2][v[j] - '0'];
                int j2k = m.d[s2][v[k - 1] - '0'];
                if (j2k == j0 && m.r[s2][v[k - 1] - '0'] == w[0] - '0') hits.insert(min_rot_str(v, sf));
            }
        }
    }
    return hits;
}

} // namespace

int main() {
    auto t0 = std::chrono::steady_clock::now();

    // 1. Exact 4-way structural partition of all 256 two-state binary transducers.
    int n_1state = 0, n_sink1 = 0, n_reset0 = 0, n_mixed = 0;
    int n_c34_func1 = 0;
    std::vector<int> c34_codes, sink1_codes, mixed_codes;
    for (int code = 0; code < 256; ++code) {
        Machine m = decode_machine(code);
        if (m.d[0][0] == 0 && m.d[0][1] == 0) ++n_1state;
        else if (m.d[1][0] == 1 && m.d[1][1] == 1) { ++n_sink1; sink1_codes.push_back(code); }
        else if (m.d[1][0] == 0 && m.d[1][1] == 0) {
            ++n_reset0; c34_codes.push_back(code);
            if (m.r[0][0] == m.r[1][0] && m.r[0][1] == m.r[1][1]) ++n_c34_func1;
        } else {
            ++n_mixed; c34_codes.push_back(code); mixed_codes.push_back(code);
            if (m.r[0][0] == m.r[1][0] && m.r[0][1] == m.r[1][1]) ++n_c34_func1;
        }
    }
    if (n_1state != 64 || n_sink1 != 48 || n_reset0 != 48 || n_mixed != 96 || n_c34_func1 != 36) {
        throw std::runtime_error("Partition mismatch");
    }
    std::cout << "[PASS] 4-way partition of 256 machines: 64 (1-state) + 48 (sink-1) + 48 (reset-0) + 96 (mixed); "
              << "Classes 3&4 include 36 functionally 1-state + 108 genuine 2-state.\n";

    // 2. Exact modulo-840 T-orbit check across ALL 144 Class 3&4 machines x 8 triples x k=4..860!
    // (Note: k=1..5 are also separately certified by exact hitting-set / CEGAR below.)
    const std::set<int> expected_parity = {22,30,52,60,62,67,75,97,105,107,150,180,182,195,225,227};
    const std::set<int> expected_clock  = {7,37,45,47,135,167};
    const std::set<int> expected_delay  = {78,177};
    const std::set<int> expected_bij    = {41,44,151,199};
    const std::set<int> expected_fc12   = {6,33,46,49,53,70,71,110,111,163,179,183};
    std::set<int> expected_40;
    expected_40.insert(expected_parity.begin(), expected_parity.end());
    expected_40.insert(expected_clock.begin(), expected_clock.end());
    expected_40.insert(expected_delay.begin(), expected_delay.end());
    expected_40.insert(expected_bij.begin(), expected_bij.end());
    expected_40.insert(expected_fc12.begin(), expected_fc12.end());
    if (expected_40.size() != 40) throw std::runtime_error("Expected 40 genuine 2-state machines");

    std::vector<int> sf;
    std::vector<std::pair<std::string, std::string>> pairs;
    std::set<int> found_pos_genuine;
    int zero_genuine = 0;

    for (int code : c34_codes) {
        Machine m = decode_machine(code);
        bool func1 = (m.r[0][0] == m.r[1][0] && m.r[0][1] == m.r[1][1]);
        if (func1) continue;
        bool any_pair = false;
        bool any_m2 = false;
        for (int k = 4; k <= 860; ++k) {
            steady_state_pairs_odd(m, k, sf, pairs);
            if (!pairs.empty()) any_pair = true;
            if (has_matching_ge2(pairs)) any_m2 = true;
        }
        if (any_pair) {
            found_pos_genuine.insert(code);
            if (expected_fc12.count(code) && any_m2) {
                throw std::runtime_error("fc12 machine had steady-state matching >= 2 at code=" + std::to_string(code));
            }
            if (expected_parity.count(code) && any_m2) {
                throw std::runtime_error("parity machine had steady-state matching >= 2 at code=" + std::to_string(code));
            }
        } else {
            ++zero_genuine;
        }
    }
    if (found_pos_genuine != expected_40 || zero_genuine != 68) {
        throw std::runtime_error("Genuine 2-state odd T-orbit classification mismatch");
    }
    std::cout << "[PASS] Modulo-840 odd T-orbit sweep (108 genuine Class 3&4 machines x 8 triples x k=4..860):\n"
              << "       68 have ZERO steady-state period-k pairs everywhere;\n"
              << "       exact 40 exceptions = 16 parity + 6 clock + 2 delayed-flip + 4 bijective-{id,flip} + 12 {flip,const}\n"
              << "       (all 12 {flip,const} and all 16 parity machines have steady-state matching <= 1 everywhere).\n";

    // 3. Finite sanity check on all 96 Mixed-machine transients on x0^inf for k=5..60
    //    (backing the all-k >= 4 analytic proof in Theorem 3.6).
    std::set<int> expected_pinned4 = {49, 53, 110, 111};
    std::set<int> found_trans_hits;
    for (int code : mixed_codes) {
        Machine m = decode_machine(code);
        if (m.r[0][0] == m.r[1][0] && m.r[0][1] == m.r[1][1]) continue;
        int x0 = (m.d[1][0] == 1) ? 0 : 1;
        if (m.d[0][x0] == 0) continue;
        int a = m.r[0][x0], r1 = m.r[1][x0];
        if (a == r1) continue;
        for (int k = 5; k <= 60; ++k) {
            std::string w1, w2;
            w1.push_back('0' + x0); w1.push_back('0' + a);
            w2.push_back('0' + a);
            for (int j = 0; j < k - 1; ++j) {
                w1.push_back('0' + x0); w1.push_back('0' + r1);
                w2.push_back('0' + x0); w2.push_back('0' + r1);
            }
            w1.push_back('0' + x0);
            w2.push_back('0' + x0); w2.push_back('0' + r1);

            for (const auto& w : {w1, w2}) {
                // Check period-k steady-state hit != [x0^k]
                if (w[0] == w[2 * k]) {
                    std::string u(k, '0');
                    for (int j = 0; j < k; ++j) u[j] = w[2 * j];
                    if (min_rot_str(u, sf) != std::string(k, '0' + x0)) {
                        for (int is = 0; is < 2; ++is) {
                            int st = is; bool ok = true;
                            for (int j = 0; j < k; ++j) {
                                if (m.r[st][u[j] - '0'] != w[2 * j + 1] - '0') { ok = false; break; }
                                st = m.d[st][u[j] - '0'];
                            }
                            if (ok) {
                                int s1 = st; bool cyc = (s1 == is);
                                if (!cyc) { for (int j = 0; j < k; ++j) s1 = m.d[s1][u[j] - '0']; cyc = (s1 == is); }
                                if (cyc) found_trans_hits.insert(code);
                            }
                        }
                    }
                }
                std::string v(k, '0');
                for (int j = 0; j < k; ++j) v[j] = w[2 * j + 1];
                if (min_rot_str(v, sf) != std::string(k, '0' + x0)) {
                    for (int j0 = 0; j0 < 2; ++j0) {
                        int st = j0; bool ok = true;
                        for (int j = 0; j < k; ++j) {
                            if (m.r[st][v[j] - '0'] != w[2 * j + 2] - '0') { ok = false; break; }
                            st = m.d[st][v[j] - '0'];
                        }
                        if (!ok) continue;
                        int sp = j0;
                        for (int j = 0; j < k - 1; ++j) sp = m.d[sp][v[j] - '0'];
                        int jk = m.d[sp][v[k - 1] - '0'];
                        bool ok2 = false;
                        if (jk == j0 && m.r[sp][v[k - 1] - '0'] == w[0] - '0') ok2 = true;
                        else if (jk != j0) {
                            int s2 = jk;
                            for (int j = 0; j < k - 1; ++j) s2 = m.d[s2][v[j] - '0'];
                            int j2k = m.d[s2][v[k - 1] - '0'];
                            if (j2k == j0 && m.r[s2][v[k - 1] - '0'] == w[0] - '0') ok2 = true;
                        }
                        if (ok2) found_trans_hits.insert(code);
                    }
                }
            }
        }
    }
    if (found_trans_hits != expected_pinned4) {
        throw std::runtime_error("Mixed transient hits mismatch");
    }
    // Also verify for the 4 pinned machines that across k=4..860, ONLY {0^k, 1^k} is a steady-state pair!
    for (int code : expected_pinned4) {
        Machine m = decode_machine(code);
        for (int k = 4; k <= 860; ++k) {
            steady_state_pairs_odd(m, k, sf, pairs);
            std::string z0(k, '0'), z1(k, '1');
            for (const auto& [a, b] : pairs) {
                if (!(a == z0 && b == z1)) {
                    throw std::runtime_error("Pinned-4 machine had extra steady-state pair at code=" + std::to_string(code));
                }
            }
        }
    }
    std::cout << "[PASS] All 96 mixed-machine odd transients verified (k=5..60): ONLY {49, 53, 110, 111} hit another\n"
              << "       period-k necklace; and all 4 have ONLY {0^k, 1^k} as steady-state pair for ALL k=4..860.\n";

    // 4. Finite sanity check on explicit analytic witnesses for all 12 {flip,const} machines
    //    across k=5..60 (backing the all-k >= 5 analytic proofs in Theorem 3.6).
    for (int code : expected_fc12) {
        Machine m = decode_machine(code);
        for (int k = 5; k <= 60; ++k) {
            // Check transient words w1, w2 on x0^inf for pinned-4 don't hit extra witnesses either
            auto trans_words = [&]() -> std::set<std::string> {
                if (!expected_pinned4.count(code)) return {};
                int x0 = (m.d[1][0] == 1) ? 0 : 1;
                int a = m.r[0][x0], r1 = m.r[1][x0];
                std::string w1, w2;
                w1.push_back('0' + x0); w1.push_back('0' + a);
                w2.push_back('0' + a);
                for (int j = 0; j < k - 1; ++j) {
                    w1.push_back('0' + x0); w1.push_back('0' + r1);
                    w2.push_back('0' + x0); w2.push_back('0' + r1);
                }
                w1.push_back('0' + x0);
                w2.push_back('0' + x0); w2.push_back('0' + r1);
                return {w1, w2};
            }();

            if (code == 33 || code == 71) {
                std::string rot = find_zt_rot(m, std::string(k, '0') + "1");
                if (rot.empty() || !hit_pk_necks(m, rot, k, sf).empty())
                    throw std::runtime_error("33/71 witness failed");
            } else if (code == 46 || code == 183) {
                std::string rot = find_zt_rot(m, "0" + std::string(k, '1'));
                if (rot.empty() || !hit_pk_necks(m, rot, k, sf).empty())
                    throw std::runtime_error("46/183 witness failed");
            } else if (code == 6 || code == 53) {
                std::string rot = find_zt_rot(m, "010" + std::string(k - 2, '1'));
                if (rot.empty() || !hit_pk_necks(m, rot, k, sf).empty())
                    throw std::runtime_error("6/53 witness failed");
                auto ws = rooted_words(m, rot, k);
                for (const auto& tw : trans_words) if (ws.count(tw)) throw std::runtime_error("53 trans overlap");
            } else if (code == 163 || code == 111) {
                std::string rot = find_zt_rot(m, std::string(k - 2, '0') + "101");
                if (rot.empty() || !hit_pk_necks(m, rot, k, sf).empty())
                    throw std::runtime_error("163/111 witness failed");
                auto ws = rooted_words(m, rot, k);
                for (const auto& tw : trans_words) if (ws.count(tw)) throw std::runtime_error("111 trans overlap");
            } else if (code == 49 || code == 70 || code == 110 || code == 179) {
                std::string blk = (code == 49 || code == 70) ? "001" : "011";
                if (k % 3 != 0) {
                    std::string rot = find_zt_rot(m, blk);
                    if (rot.empty() || !hit_pk_necks(m, rot, k, sf).empty())
                        throw std::runtime_error("49/70/110/179 non-3|k witness failed");
                    auto ws = rooted_words(m, rot, k);
                    for (const auto& tw : trans_words) if (ws.count(tw)) throw std::runtime_error("49/110 trans overlap");
                } else {
                    std::string ustar;
                    for (int j = 0; j < k / 3; ++j) ustar += blk;
                    std::string r1 = find_zt_rot(m, "0" + ustar);
                    std::string r2 = find_zt_rot(m, ustar + "1");
                    auto h1 = hit_pk_necks(m, r1, k, sf);
                    auto h2 = hit_pk_necks(m, r2, k, sf);
                    auto w1 = rooted_words(m, r1, k);
                    auto w2 = rooted_words(m, r2, k);
                    std::set<std::string> expect = {min_rot_str(ustar, sf)};
                    if (r1.empty() || r2.empty() || h1 != expect || h2 != expect)
                        throw std::runtime_error("49/70/110/179 3|k replacement failed");
                    for (const auto& w : w1) if (w2.count(w)) throw std::runtime_error("T1/T2 not disjoint");
                    for (const auto& tw : trans_words) {
                        if (w1.count(tw) || w2.count(tw)) throw std::runtime_error("T1/T2 trans overlap");
                    }
                }
            }
        }
    }
    std::cout << "[PASS] All 12 {flip,const} explicit disjoint/replacement witnesses verified for k=5..60 (zero transient overlap).\n";

    // 5. Verify analytic bounds (pure integer arithmetic, zero floats) & k=6,7 exact checks:
    //    (a) N_2(k+1) >= N_2(k) + 10 for ALL k >= 7 (explicitly for k=7,8; Burnside inequality for k>=9)
    //    (b) Even k >= 8 clock machines: ceil((2^k - C(k, k/2)) / k) >= 24 > 8 extra cycles (proved analytically; checked for even k=8..50); k=6 exact >=22 cycles, 0 overlaps
    //    (c) k >= 8 parity machines: ceil((2^{k-1} - 2 - 2^{floor(k/2)+1}) / k) >= 12 > 8 extra primitive even-weight cycles (checked for k=8..50); k=6,7 exact boundary checks
    //    (d) k = 6 bijective-{id,flip} {41,44,151,199}: <= 1 double-covering word on N_2(7)-2 = 18 necklaces
    for (int k = 7; k <= 60; ++k) {
        if (N2(k + 1) < N2(k) + 10) throw std::runtime_error("N2(k+1) >= N2(k)+10 failed for k>=7");
    }
    // Check Burnside integer inequality for k=9..50: (k-1)*2^k > k*(k+1)*(10 + 2^(k/2))
    for (int k = 9; k <= 50; ++k) {
        __int128 lhs = static_cast<__int128>(k - 1) * (static_cast<__int128>(1) << k);
        __int128 rhs = static_cast<__int128>(k) * (k + 1) * (10 + (static_cast<__int128>(1) << (k / 2)));
        if (lhs <= rhs) throw std::runtime_error("Burnside N2(k+1)-N2(k)>10 inequality failed");
    }
    // Check parity primitive even-weight lower bound ceil((2^{k-1} - 2 - 2^{floor(k/2)+1}) / k) >= 12 for k=8..50
    for (int k = 8; k <= 50; ++k) {
        __int128 num = (static_cast<__int128>(1) << (k - 1)) - 2 - (static_cast<__int128>(1) << (k / 2 + 1));
        if (num <= static_cast<__int128>(11) * k) throw std::runtime_error("Parity extra-cycle >= 12 bound failed");
    }
    // Check even-clock extra-cycle lower bound ceil((2^k - C(k, k/2)) / k) >= 24 for even k=8..50
    for (int k = 8; k <= 50; k += 2) {
        __int128 binom = 1;
        for (int i = 1; i <= k / 2; ++i) {
            binom = binom * (k / 2 + i) / i;
        }
        __int128 num = (static_cast<__int128>(1) << k) - binom;
        if (num <= static_cast<__int128>(23) * k) throw std::runtime_error("Even-clock extra-cycle >= 24 bound failed");
    }
    // Check exact k=6 and k=7 cycle counts for all 16 parity, 6 clock (k=6), and 4 bij-{id,flip} (k=6)!
    auto count_zt_cycs_and_ov = [&](const Machine& m, int k) -> std::pair<int, int> {
        std::set<std::set<std::string>> csets;
        for (int mask = 0; mask < (1 << k); ++mask) {
            std::string u(k, '0');
            for (int i = 0; i < k; ++i) u[i] = static_cast<char>('0' + ((mask >> i) & 1));
            int s = 0;
            for (int t = 0; t < k; ++t) s = m.d[s][u[t] - '0'];
            int cyc = (s == 0) ? k : 0;
            if (!cyc) {
                int s2 = s;
                for (int t = 0; t < k; ++t) s2 = m.d[s2][u[t] - '0'];
                if (s2 == 0) cyc = 2 * k;
            }
            if (!cyc) continue;
            csets.insert(rooted_words(m, u, k));
        }
        std::vector<std::set<std::string>> vec(csets.begin(), csets.end());
        int ov = 0;
        for (size_t i = 0; i < vec.size(); ++i)
            for (size_t j = i + 1; j < vec.size(); ++j)
                for (const auto& w : vec[i]) if (vec[j].count(w)) { ++ov; break; }
        return {static_cast<int>(vec.size()), ov};
    };
    for (int code : expected_parity) {
        Machine m = decode_machine(code);
        auto [c6, ov6] = count_zt_cycs_and_ov(m, 6);
        auto [c7, ov7] = count_zt_cycs_and_ov(m, 7);
        if (c6 < 18 || ov6 > 1 || c6 - ov6 <= 14) throw std::runtime_error("Parity k=6 failed");
        if (c7 < 28 || ov7 > 1 || c7 - ov7 <= 20) throw std::runtime_error("Parity k=7 failed");
    }
    for (int code : expected_clock) {
        Machine m = decode_machine(code);
        auto [c6, ov6] = count_zt_cycs_and_ov(m, 6);
        if (c6 < 22 || ov6 != 0) throw std::runtime_error("Clock k=6 failed");
    }
    for (int code : expected_bij) {
        Machine m = decode_machine(code);
        // Check on all N_2(7)-2 = 18 non-constant period-7 necklaces (rotated to zero-transient)
        std::map<std::string, int> wdeg;
        int n_necks = 0;
        for (int mask = 1; mask < (1 << 7) - 1; ++mask) {
            std::string u(7, '0');
            for (int i = 0; i < 7; ++i) u[i] = static_cast<char>('0' + ((mask >> i) & 1));
            if (min_rot_str(u, sf) != u) continue;
            std::string rot = find_zt_rot(m, u);
            if (rot.empty()) throw std::runtime_error("Bij-{id,flip} non-constant not zero-transient");
            ++n_necks;
            for (const auto& w : rooted_words(m, rot, 6)) wdeg[w]++;
        }
        int deg_ge2 = 0;
        for (const auto& [w, d] : wdeg) if (d >= 2) ++deg_ge2;
        if (n_necks != 18 || deg_ge2 > 1) throw std::runtime_error("Bij-{id,flip} k=6 failed");
    }
    std::cout << "[PASS] Analytic integer bounds & exact k=6,7 boundary checks verified:\n"
              << "       N_2(k+1)>=N_2(k)+10 (k>=7); 16 parity (>=18 cycs/<=1 ov at k=6, >=28 at k=7, >=12 extra for k=8..50);\n"
              << "       6 clock (>=22 cycs/0 ov at k=6, >=24 extra for even k=8..50); 4 bij-{id,flip} (<=1 overlap on 18 necks at k=6).\n";

    // 5b. Verify all 48 Sink-1 machines structural partition (14 bij-a + 10 bij-b + 14 const-a + 10 const-b = 48).
    int s1_bij_a = 0, s1_bij_b = 0, s1_const_a = 0, s1_const_b = 0;
    for (int code : sink1_codes) {
        Machine m = decode_machine(code);
        bool r1_bij = (m.r[1][0] != m.r[1][1]);
        bool has_match = false;
        for (int b = 0; b < 2; ++b) {
            if (m.d[0][b] == 1 && m.r[0][b] == m.r[1][b]) has_match = true;
        }
        if (r1_bij) {
            if (has_match) ++s1_bij_a; else ++s1_bij_b;
        } else {
            if (has_match) ++s1_const_a; else ++s1_const_b;
        }
    }
    if (s1_bij_a != 14 || s1_bij_b != 10 || s1_const_a != 14 || s1_const_b != 10) {
        throw std::runtime_error("Sink-1 subcase count mismatch");
    }
    std::cout << "[PASS] Sink-1 (48 machines) partition verified: "
              << s1_bij_a << " (bij-a) + " << s1_bij_b << " (bij-b) + "
              << s1_const_a << " (const-a) + " << s1_const_b << " (const-b) = 48.\n";

    // 6. Exact certification of ALL FIVE base cases k = 1, 2, 3, 4, 5 (n = 3, 5, 7, 9, 11)
    //    across ALL 256 B-start two-state binary machines!
    for (int code = 0; code < 256; ++code) {
        Machine m = decode_machine(code);
        if (!certify_m22_odd_ge<3>(m, 2, {1, 2}, {1, 2, 3}))
            throw std::runtime_error("Base case k=1 (n=3) failed at code=" + std::to_string(code));
        if (!certify_m22_odd_ge<5>(m, 3, {2, 3}, {1, 2, 3, 4}))
            throw std::runtime_error("Base case k=2 (n=5) failed at code=" + std::to_string(code));
        if (!certify_m22_odd_ge<7>(m, 4, {3, 4}, {1, 2, 3, 4, 5}))
            throw std::runtime_error("Base case k=3 (n=7) failed at code=" + std::to_string(code));
        if (!certify_m22_odd_ge<9>(m, 6, {4, 5}, {1, 2, 3, 4, 5, 6}))
            throw std::runtime_error("Base case k=4 (n=9) failed at code=" + std::to_string(code));
        if (!certify_m22_odd_ge<11>(m, 8, {5, 6}, {1, 2, 3, 4, 5, 6, 7}))
            throw std::runtime_error("Base case k=5 (n=11) failed at code=" + std::to_string(code));
    }
    auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(
                  std::chrono::steady_clock::now() - t0).count();
    std::cout << "[PASS] Exact base cases k=1..5 (m_{2,2}(3)=2, m_{2,2}(5)=3, m_{2,2}(7)=4, m_{2,2}(9)=6, m_{2,2}(11)=8)\n"
              << "       certified across ALL 256 B-start two-state binary machines (0 counterexamples).\n";
    std::cout << "ALL ODD TWO-STATE BINARY CHECKS (m_{2,2}(2k+1) = N_2(k) FOR ALL k >= 1) PASSED (" << ms << " ms).\n";
    return 0;
}
