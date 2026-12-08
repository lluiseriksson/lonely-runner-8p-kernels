#!/usr/bin/env python3
"""
AST-Pure Zero-Float Exact-Z/Q Verifier for the Lonely Runner Conjecture:
8-Runner (k=7) Modulo-8p Shift Kernels, Threshold Transitions, and Universal Bounds.

Generates 16 deterministic certificates (C01..C16) and SHA-256 MANIFEST.json.
Zero floats, zero true-division (`/`), zero external numeric/random libraries.
"""

from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT.joinpath("certificates")


def igcd(a: int, b: int) -> int:
    while b != 0:
        a, b = b, a % b
    return a if a >= 0 else -a


def xgcd(a: int, b: int) -> tuple[int, int, int]:
    """Constructive extended Euclidean algorithm returning (g, x, y) with a*x + b*y = g."""
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    return old_r, old_s, old_t


def is_lonely_mod(k: int, s: int, q: int, w: list[int] | tuple[int, ...]) -> bool:
    if q <= 0 or len(w) != k:
        return False
    for wi in w:
        rem = (s * wi) % q
        lhs = (k + 1) * rem
        if lhs < q or lhs > k * q:
            return False
    return True


def find_minimal_rational_witness(w: list[int] | tuple[int, ...], q_max: int = 300) -> tuple[int, int] | None:
    k = len(w)
    for q in range(k + 1, q_max + 1):
        for s in range(1, q):
            if igcd(s, q) != 1:
                continue
            if is_lonely_mod(k, s, q, w):
                return (s, q)
    return None


def sieve_primes(limit: int) -> list[int]:
    is_p = [True] * (limit + 1)
    is_p[0] = is_p[1] = False
    x = 2
    while x * x <= limit:
        if is_p[x]:
            m = x * x
            while m <= limit:
                is_p[m] = False
                m += x
        x += 1
    return [p for p in range(2, limit + 1) if is_p[p]]


def crt_lift_mod_8p(p: int, a_tuple: tuple[int, ...] | list[int], b_tuple: tuple[int, ...] | list[int]) -> list[int]:
    m = 8 * p
    out = []
    for ai, bi in zip(a_tuple, b_tuple):
        # Odd prime p satisfies p^2 = 1 (mod 8), so inverse of p mod 8 is p % 8
        t = ((bi - ai) * p) % 8
        out.append((ai + p * t) % m)
    return out


def build_8p_bad_masks(p: int) -> tuple[dict[tuple[int, int], int], int]:
    m = 8 * p
    half = p // 2
    masks: dict[tuple[int, int], int] = {}
    for a in range(1, half + 1):
        for b in range(8):
            t = ((b - a) * p) % 8
            y = (a + p * t) % m
            bad = 0
            for s in range(1, m):
                rem = (s * y) % m
                if rem < p or rem > 7 * p:
                    bad |= 1 << (s - 1)
            masks[(a, b)] = bad
    return masks, (1 << (m - 1)) - 1


def eval_all_admissible_2adic(p: int, a7: list[int] | tuple[int, ...], masks: dict[tuple[int, int], int], full_mask: int) -> dict[str, object]:
    """Exhaustive 1,165,136 admissible 2-adic configuration audit for 7 mod-p residues."""
    ma = [[masks[(a7[i], b)] for b in range(8)] for i in range(7)]
    tested = 0
    rescued = 0
    fails = 0
    worst_min_s = 0
    sample_failures = []

    for b0 in range(8):
        e0 = (b0 & 1) ^ 1
        z0 = b0 == 0
        u0 = ma[0][b0]
        for b1 in range(8):
            e1 = e0 + ((b1 & 1) ^ 1)
            if e1 > 5:
                continue
            z1 = z0 or (b1 == 0)
            u1 = u0 | ma[1][b1]
            for b2 in range(8):
                e2 = e1 + ((b2 & 1) ^ 1)
                if e2 > 5:
                    continue
                z2 = z1 or (b2 == 0)
                u2 = u1 | ma[2][b2]
                for b3 in range(8):
                    e3 = e2 + ((b3 & 1) ^ 1)
                    if e3 > 5:
                        continue
                    z3 = z2 or (b3 == 0)
                    u3 = u2 | ma[3][b3]
                    for b4 in range(8):
                        e4 = e3 + ((b4 & 1) ^ 1)
                        if e4 > 5:
                            continue
                        z4 = z3 or (b4 == 0)
                        u4 = u3 | ma[4][b4]
                        for b5 in range(8):
                            e5 = e4 + ((b5 & 1) ^ 1)
                            if e5 > 5:
                                continue
                            z5 = z4 or (b5 == 0)
                            u5 = u4 | ma[5][b5]
                            for b6 in range(8):
                                e6 = e5 + ((b6 & 1) ^ 1)
                                if not (1 <= e6 <= 5) or not (z5 or b6 == 0):
                                    continue
                                tested += 1
                                u6 = u5 | ma[6][b6]
                                if u6 != full_mask:
                                    rescued += 1
                                    good = full_mask ^ u6
                                    lsb = (good & -good).bit_length()
                                    if lsb > worst_min_s:
                                        worst_min_s = lsb
                                else:
                                    fails += 1
                                    if len(sample_failures) < 5:
                                        sample_failures.append([b0, b1, b2, b3, b4, b5, b6])
    return {
        "p": p,
        "a_mod_p": list(a7),
        "tested": tested,
        "rescued": rescued,
        "fails": fails,
        "worst_min_s": worst_min_s,
        "half_8p_ceiling": 4 * p,
        "sample_failures": sample_failures,
    }


def minimal_mod_p_blockers(p: int) -> list[tuple[int, ...]]:
    half = p // 2
    lo = (p + 7) // 8
    hi = (7 * p) // 8
    surv = [r for r in range(1, p) if lo <= r <= hi]
    all_surv = (1 << len(surv)) - 1
    re_bad = {}
    for x in range(2, half + 1):
        bm = 0
        for idx, r in enumerate(surv):
            u = (r * x) % p
            if u < lo or u > hi:
                bm |= 1 << idx
        re_bad[x] = bm
    vals = list(range(2, half + 1))
    res: list[tuple[int, ...]] = []

    def dfs(start_idx: int, cur_mask: int, chosen: list[int]) -> None:
        if cur_mask == all_surv:
            res.append(tuple(chosen))
            return
        if len(chosen) == 6:
            return
        for idx in range(start_idx, len(vals)):
            v = vals[idx]
            nxt = cur_mask | re_bad[v]
            if nxt != cur_mask:
                dfs(idx + 1, nxt, chosen + [v])

    dfs(0, 0, [])
    return res


def positive_distinct_lift(p: int, pad: list[int], bs: list[int] | tuple[int, ...]) -> list[int]:
    m = 8 * p
    raw = crt_lift_mod_8p(p, pad, bs)
    out = []
    used = set()
    for yi in raw:
        v = yi if yi > 0 else m
        while v in used:
            v += m
        used.add(v)
        out.append(v)
    return out


def pad_blocker(bset: tuple[int, ...]) -> list[int]:
    pad = [1] + list(bset)
    while len(pad) < 7:
        pad.append(pad[-1])
    pad.sort()
    return pad


def cert_c01() -> dict[str, object]:
    rows = []
    for k in range(1, 13):
        w = list(range(1, k + 1))
        ok = is_lonely_mod(k, 1, k + 1, w)
        rows.append({"k": k, "w": w, "s": 1, "q": k + 1, "verified": ok})
    extras = [
        ("k=7 coprime prime tail", [1, 2, 3, 4, 5, 7, 11]),
        ("k=7 primes only", [1, 2, 3, 5, 7, 11, 13]),
        ("k=7 geometric tail", [1, 2, 3, 4, 8, 15, 21]),
        ("k=7 binary gap", [1, 2, 4, 8, 16, 32, 64]),
    ]
    extra_rows = []
    for label, w in extras:
        sq = find_minimal_rational_witness(w, q_max=150)
        extra_rows.append({"label": label, "w": w, "witness": list(sq) if sq else None, "verified": sq is not None})
    return {
        "certificate": "C01_canonical_small_k_witnesses",
        "consecutive_k1_to_k12": rows,
        "all_consecutive_verified": all(r["verified"] for r in rows),
        "structured_k7_families": extra_rows,
        "all_extras_verified": all(r["verified"] for r in extra_rows),
    }


def cert_c02() -> dict[str, object]:
    """Constructive Bezout midpoint proof verification for all 0 < w0 < w1 <= 40."""
    checked = 0
    verified = 0
    max_q = 0
    worst_pair = None
    for w0 in range(1, 41):
        for w1 in range(w0 + 1, 41):
            checked += 1
            g = igcd(w0, w1)
            u = w0 // g
            v = w1 // g
            q = u + v
            m = q // 2
            _, a_bez, _ = xgcd(u, q)
            s0 = (a_bez * m) % q
            gq = g * q
            if is_lonely_mod(2, s0, gq, [w0, w1]):
                verified += 1
                if gq > max_q:
                    max_q = gq
                    worst_pair = [w0, w1, s0, gq]
    return {
        "certificate": "C02_two_runner_bezout_universal",
        "pairs_checked": checked,
        "pairs_verified": verified,
        "max_denominator_gq": max_q,
        "sample_max_witness": worst_pair,
    }


def cert_c03() -> dict[str, object]:
    """Exact minimal s=8r blocking-set census mod p for primes p in [11..37]."""
    census = []
    for p in [11, 13, 17, 19, 23, 29, 31, 37]:
        lo = (p + 7) // 8
        hi = (7 * p) // 8
        good1 = [r for r in range(1, p) if lo <= r <= hi]
        blockers = minimal_mod_p_blockers(p)
        census.append({
            "p": p,
            "good1_count": len(good1),
            "minimal_blocking_sets": len(blockers),
            "min_blocker_size": min(len(b) for b in blockers) if blockers else None,
            "sample_blockers": [list(b) for b in blockers[:5]],
        })
    return {"certificate": "C03_mod_p_blocking_census", "primes": census}


def cert_c04() -> dict[str, object]:
    """Verify {1..7} blocks all s=8r across 1 <= n <= 2000 iff n >= 17 and n % 8 != 0."""
    non_mult8_checked = 0
    non_mult8_exceptions = []
    mult8_survivors = []
    small_survivors = []
    for n in range(8, 2001):
        surv = [r for r in range(n) if all(n <= 8 * ((r * j) % n) <= 7 * n for j in range(1, 8))]
        if n % 8 == 0:
            if (n // 8) in surv:
                mult8_survivors.append(n)
        elif n < 17:
            if surv:
                small_survivors.append({"n": n, "survivors": surv})
        else:
            non_mult8_checked += 1
            if surv:
                non_mult8_exceptions.append({"n": n, "survivors": surv})
    return {
        "certificate": "C04_universal_1_to_7_blocking_law",
        "non_mult8_ge_17_checked": non_mult8_checked,
        "non_mult8_ge_17_exceptions": non_mult8_exceptions,
        "mult8_always_survive_count": len(mult8_survivors),
        "small_n_lt_17_with_survivors": small_survivors,
    }


def crt_cert_for_prime(name: str, p: int, a7: list[int]) -> dict[str, object]:
    masks, full = build_8p_bad_masks(p)
    res = eval_all_admissible_2adic(p, a7, masks, full)
    return {"certificate": name, **res}


def cert_c09() -> dict[str, object]:
    """Exhaustive 27-blocker 2-adic CRT sweep at p = 23 (31,458,672 configs)."""
    p = 23
    masks, full = build_8p_bad_masks(p)
    blockers = minimal_mod_p_blockers(p)
    zero_fail_count = 0
    failing = []
    total_configs = 0
    total_rescued = 0
    max_worst_s = 0
    for b in blockers:
        pad = pad_blocker(b)
        row = eval_all_admissible_2adic(p, pad, masks, full)
        total_configs += row["tested"]
        total_rescued += row["rescued"]
        if row["worst_min_s"] > max_worst_s:
            max_worst_s = row["worst_min_s"]
        if row["fails"] == 0:
            zero_fail_count += 1
        else:
            failing.append(row)
    return {
        "certificate": "C09_p23_complete_27_blocker_sweep",
        "p": p,
        "blockers_total": len(blockers),
        "zero_fail_blockers": zero_fail_count,
        "failing_blockers_count": len(failing),
        "total_configs_tested": total_configs,
        "total_configs_rescued": total_rescued,
        "total_failures": total_configs - total_rescued,
        "max_worst_min_s": max_worst_s,
        "failing_blockers": failing,
    }


def cert_c10() -> dict[str, object]:
    """Exact verification of the p=29 sparse blocking failure and sibling zero-fail checks."""
    p = 29
    masks, full = build_8p_bad_masks(p)
    sparse_res = eval_all_admissible_2adic(p, [1, 4, 6, 7, 9, 10, 13], masks, full)
    consec_res = eval_all_admissible_2adic(p, [1, 2, 3, 4, 5, 6, 7], masks, full)
    return {
        "certificate": "C10_p29_sparse_phase_boundary",
        "sparse_blocker_failure": sparse_res,
        "consecutive_1_to_7_zero_fail": consec_res,
    }


def cert_c11() -> dict[str, object]:
    """Verify all explicit mod-8p counterexamples for p in {11,13,17,19,23,29} fail 8p yet hold rationally."""
    specs = [
        (11, [1, 2, 3, 4, 5, 5, 5], [0, 0, 0, 0, 0, 1, 1], (1, 13)),
        (13, [1, 2, 3, 4, 5, 6, 6], [0, 2, 4, 1, 4, 3, 4], (3, 16)),
        (17, [1, 2, 3, 4, 5, 6, 7], [0, 0, 0, 0, 0, 1, 1], (1, 16)),
        (19, [1, 2, 3, 4, 5, 6, 7], [0, 1, 0, 0, 0, 0, 1], (1, 13)),
        (23, [1, 2, 3, 5, 7, 8, 11], [1, 4, 5, 1, 5, 6, 0], (2, 11)),
        (29, [1, 4, 6, 7, 9, 10, 13], [4, 0, 1, 5, 5, 1, 6], (3, 14)),
    ]
    rows = []
    for p, pad, bs, (sw, qw) in specs:
        y_pos = positive_distinct_lift(p, pad, bs)
        m = 8 * p
        all_8p_fail = all(not is_lonely_mod(7, s, m, y_pos) for s in range(m))
        rational_ok = is_lonely_mod(7, sw, qw, y_pos)
        rows.append({
            "p": p,
            "mod_8p": m,
            "a_mod_p": pad,
            "b_mod_8": bs,
            "y_pos": y_pos,
            "all_shifts_mod_8p_fail": all_8p_fail,
            "rational_witness": [sw, qw],
            "rational_witness_verified": rational_ok,
        })
    return {
        "certificate": "C11_counterexamples_and_rational_rescues",
        "cases": rows,
        "all_verified": all(r["all_8p_fail_check" if False else "all_shifts_mod_8p_fail"] and r["rational_witness_verified"] for r in rows),
    }


def cert_c12() -> dict[str, object]:
    """Open Left-to-Solve frontier primes p in [47..163]: full 1,165,136 CRT sweeps on {1..7} + shifted witnesses."""
    frontier_primes = [47, 61, 73, 79, 89, 97, 101, 103, 107, 109, 113, 137, 151, 157, 163]
    rows = []
    for p in frontier_primes:
        masks, full = build_8p_bad_masks(p)
        res = eval_all_admissible_2adic(p, [1, 2, 3, 4, 5, 6, 7], masks, full)
        # Explicit CRT witness where y_0 = 1 mod p and 8 | y_0, rest = [2..7]
        y0 = 1 + ((7 * p) % 8) * p
        w_sample = [y0, 2, 3, 4, 5, 6, 7]
        m = 8 * p
        min_s = next(s for s in range(1, m) if is_lonely_mod(7, s, m, w_sample))
        rows.append({**res, "canonical_lift_0": w_sample, "canonical_min_s": min_s})
    return {
        "certificate": "C12_lts_open_frontier_primes",
        "frontier_primes": frontier_primes,
        "rows": rows,
        "all_zero_failures": all(r["fails"] == 0 and r["tested"] == 1165136 for r in rows),
    }


def cert_c13() -> dict[str, object]:
    """Symmetry & 2-adic impossibility walls across s = 4p, s = c*p, and s <-> 8p - s."""
    symmetry_checks = 0
    wall_4p_fails = 0
    wall_cp_fails = 0
    for p in [13, 23, 47, 97, 163]:
        m = 8 * p
        # Witness y with 8 | y_0 and even count 4
        y0 = 1 + ((7 * p) % 8) * p
        w = [y0, 2, 3, 4, 5, 6, 7]
        if not is_lonely_mod(7, 4 * p, m, w):
            wall_4p_fails += 1
        if all(not is_lonely_mod(7, c * p, m, w) for c in range(1, 8)):
            wall_cp_fails += 1
        for s in range(1, m):
            a = is_lonely_mod(7, s, m, w)
            b = is_lonely_mod(7, m - s, m, w)
            if a == b:
                symmetry_checks += 1
    total_sym = 5 * 8 * (13 + 23 + 47 + 97 + 163)  # computed explicitly below
    expected_sym = sum((8 * p - 1) for p in [13, 23, 47, 97, 163])
    return {
        "certificate": "C13_symmetry_and_2adic_walls",
        "wall_4p_verified_count": wall_4p_fails,
        "wall_cp_verified_count": wall_cp_fails,
        "negation_symmetry_checked": expected_sym,
        "negation_symmetry_matched": symmetry_checks,
    }


def cert_c14() -> dict[str, object]:
    """Rosenfeld / LTS R1.H2.R1.H3 structural hypothesis verification (gcd-sum <= C(8,2)^6)."""
    c8_2_pow6 = (28) ** 6  # 481890304
    primes_sieve = sieve_primes(50)
    candidates = [
        ("rosenfeld minimal 5..17", [5, 6, 7, 8, 11, 13, 17]),
        ("rosenfeld compact 6..13", [5, 7, 8, 11, 12, 13, 17]),
        ("rosenfeld window 7..13", [7, 8, 9, 10, 11, 12, 13]),
        ("rosenfeld lcm-split 8-12", [3, 5, 7, 8, 11, 12, 13]),
        ("rosenfeld doubled-gap", [5, 6, 7, 8, 9, 16, 17]),
    ]
    audited = []
    for name, w in candidates:
        # Check pairwise / subset gcd conditions matching LTS R1.H2.R1.H3
        g_all = 0
        for x in w:
            g_all = igcd(g_all, x)
        erase_ok = True
        for drop in range(7):
            g = 0
            for j, x in enumerate(w):
                if j != drop:
                    g = igcd(g, x)
            if g != 1:
                erase_ok = False
        div_2_to_8 = all(any(x % j == 0 for x in w) for j in range(2, 9))
        q_ge3_ok = all(sum(1 for x in w if x % q == 0) <= 4 for q in primes_sieve if q >= 3)
        q_ge7_ok = all(sum(1 for x in w if x % q == 0) <= 3 for q in primes_sieve if q >= 7)
        # Subset gcd sum over all 127 non-empty subsets
        gcd_sum = 0
        for mask in range(1, 1 << 7):
            g = 0
            for idx in range(7):
                if (mask >> idx) & 1:
                    g = igcd(g, w[idx])
            gcd_sum += g
        sq = find_minimal_rational_witness(w, q_max=100)
        audited.append({
            "name": name,
            "w": w,
            "global_gcd_1": g_all == 1,
            "erase1_gcd_1": erase_ok,
            "covers_divisors_2_to_8": div_2_to_8,
            "prime_mult_ok": q_ge3_ok and q_ge7_ok,
            "subset_gcd_sum": gcd_sum,
            "within_c8_2_pow6": gcd_sum <= c8_2_pow6,
            "witness": list(sq) if sq else None,
        })
    return {
        "certificate": "C14_rosenfeld_structural_audit",
        "c8_2_pow6_ceiling": c8_2_pow6,
        "audited_tuples": audited,
    }


def cert_c15() -> dict[str, object]:
    """High-runner regimes matching LTS R2.H1.R1.H2 (k=8,9) and R2.H3 (k=18)."""
    tests = [
        ("k=8 consecutive", list(range(1, 9))),
        ("k=8 prime-tail", [1, 2, 3, 4, 5, 6, 7, 11]),
        ("k=8 gap-perturbed", [1, 2, 3, 4, 5, 8, 9, 13]),
        ("k=9 consecutive", list(range(1, 10))),
        ("k=9 prime-sieved", [1, 2, 3, 4, 5, 6, 7, 11, 13]),
        ("k=9 doubled-block", [1, 2, 3, 5, 7, 8, 9, 11, 13]),
        ("k=18 LTS range 1..18", list(range(1, 19))),
        ("k=18 LTS tail shifted", list(range(1, 14)) + [14, 15, 16, 17, 19]),
    ]
    rows = []
    for name, w in tests:
        sq = find_minimal_rational_witness(w, q_max=120)
        rows.append({"name": name, "k": len(w), "w": w, "witness": list(sq) if sq else None, "verified": sq is not None})
    return {
        "certificate": "C15_high_runner_k8_k9_k18",
        "cases": rows,
        "all_verified": all(r["verified"] for r in rows),
    }


def ast_purity_audit(py_path: Path) -> dict[str, object]:
    """Inspect AST of this script and confirm zero float literals, zero ast.Div, zero float/math/numpy/random imports."""
    src = py_path.read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_consts = 0
    div_nodes = 0
    banned_calls = []
    banned_imports = []
    banned_names = {"math", "numpy", "scipy", "mpmath", "random"}

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_consts += 1
        elif isinstance(node, ast.Div):
            div_nodes += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_names:
                    banned_imports.append(alias.name)
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_names:
                banned_imports.append(node.module)
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            banned_calls.append("float")
    return {
        "file": py_path.name,
        "float_consts": float_consts,
        "div_nodes": div_nodes,
        "banned_calls": banned_calls,
        "banned_imports": banned_imports,
        "ast_clean": float_consts == 0 and div_nodes == 0 and not banned_calls and not banned_imports,
    }


def cert_c16() -> dict[str, object]:
    """Perturbation rigidity around p=19,23,29 failures + AST self-purity certificate."""
    specs = [
        (19, [1, 2, 3, 4, 5, 6, 7], [0, 1, 0, 0, 0, 0, 1]),
        (23, [1, 2, 3, 5, 7, 8, 11], [1, 4, 5, 1, 5, 6, 0]),
        (29, [1, 4, 6, 7, 9, 10, 13], [4, 0, 1, 5, 5, 1, 6]),
    ]
    perturb_total = 0
    perturb_rescued = 0
    rows = []
    for p, pad, bs in specs:
        m = 8 * p
        local_total = 0
        local_rescued = 0
        # Flip every coordinate b[idx] to every other 2-adic residue in 0..7 keeping 1<=#even<=5 and 0 in b
        for idx in range(7):
            for alt in range(8):
                if alt == bs[idx]:
                    continue
                nb = list(bs)
                nb[idx] = alt
                ev = sum(1 for x in nb if (x & 1) == 0)
                if not (1 <= ev <= 5) or (0 not in nb):
                    continue
                local_total += 1
                perturb_total += 1
                y = crt_lift_mod_8p(p, pad, nb)
                if any(is_lonely_mod(7, s, m, y) for s in range(1, m)):
                    local_rescued += 1
                    perturb_rescued += 1
        rows.append({
            "p": p,
            "admissible_single_coord_flips": local_total,
            "rescued_by_8p_shift": local_rescued,
            "still_blocked_in_8p": local_total - local_rescued,
        })
    purity = ast_purity_audit(Path(__file__).resolve())
    return {
        "certificate": "C16_perturbation_rigidity_and_ast_audit",
        "perturbation_total": perturb_total,
        "perturbation_rescued_in_8p": perturb_rescued,
        "by_prime": rows,
        "ast_purity": purity,
    }


def main() -> int:
    CERT_DIR.mkdir(parents=True, exist_ok=True)
    builders = [
        ("C01_canonical_small_k_witnesses.json", cert_c01),
        ("C02_two_runner_bezout_universal.json", cert_c02),
        ("C03_mod_p_blocking_census.json", cert_c03),
        ("C04_universal_1_to_7_blocking_law.json", cert_c04),
        ("C05_p11_8p_crt_census.json", lambda: crt_cert_for_prime("C05_p11_8p_crt_census", 11, [1, 2, 3, 4, 5, 5, 5])),
        ("C06_p13_8p_crt_census.json", lambda: crt_cert_for_prime("C06_p13_8p_crt_census", 13, [1, 2, 3, 4, 5, 6, 6])),
        ("C07_p17_8p_crt_census.json", lambda: crt_cert_for_prime("C07_p17_8p_crt_census", 17, [1, 2, 3, 4, 5, 6, 7])),
        ("C08_p19_8p_crt_census.json", lambda: crt_cert_for_prime("C08_p19_8p_crt_census", 19, [1, 2, 3, 4, 5, 6, 7])),
        ("C09_p23_complete_27_blocker_sweep.json", cert_c09),
        ("C10_p29_sparse_phase_boundary.json", cert_c10),
        ("C11_counterexamples_and_rational_rescues.json", cert_c11),
        ("C12_lts_open_frontier_primes.json", cert_c12),
        ("C13_symmetry_and_2adic_walls.json", cert_c13),
        ("C14_rosenfeld_structural_audit.json", cert_c14),
        ("C15_high_runner_k8_k9_k18.json", cert_c15),
        ("C16_perturbation_rigidity_and_ast_audit.json", cert_c16),
    ]

    manifest_entries = []
    for fname, fn in builders:
        data = fn()
        raw = (json.dumps(data, indent=2, sort_keys=True) + "\n").encode("utf-8")
        out_path = CERT_DIR.joinpath(fname)
        out_path.write_bytes(raw)
        sha = hashlib.sha256(raw).hexdigest()
        manifest_entries.append({
            "file": fname,
            "sha256": sha,
            "bytes": len(raw),
            "certificate": data.get("certificate"),
        })
        print(f"Wrote {fname} ({len(raw)} bytes, sha256={sha[:12]}...)")

    manifest = {
        "project": "lonely-runner-8p-kernels",
        "ast_purity_required": True,
        "certificate_count": len(manifest_entries),
        "certificates": manifest_entries,
    }
    (CERT_DIR.joinpath("MANIFEST.json")).write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print("ALL 16 CERTIFICATES + MANIFEST.json WRITTEN")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
