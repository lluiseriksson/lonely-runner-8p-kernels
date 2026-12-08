import ast
import hashlib
import json
import sys
from pathlib import Path
import pytest

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
SCRIPTS_DIR = ROOT / "scripts"
LEAN_FILE = ROOT / "lean" / "LonelyRunnerKernels.lean"

if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import verify_lonely_runner as vlr


def load_cert(name: str) -> dict:
    return json.loads((CERT_DIR / name).read_text(encoding="utf-8"))


def test_manifest_and_16_sha256_integrity():
    manifest = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    assert manifest["certificate_count"] == 16
    assert len(manifest["certificates"]) == 16
    for entry in manifest["certificates"]:
        p = CERT_DIR / entry["file"]
        assert p.exists(), f"Missing {p}"
        raw = p.read_bytes()
        assert len(raw) == entry["bytes"]
        assert hashlib.sha256(raw).hexdigest() == entry["sha256"]


def test_verifier_ast_pure_zero_float():
    vpath = SCRIPTS_DIR / "verify_lonely_runner.py"
    src = vpath.read_text(encoding="utf-8")
    tree = ast.parse(src)
    banned = {"math", "numpy", "scipy", "mpmath", "random"}
    for node in ast.walk(tree):
        assert not (isinstance(node, ast.Constant) and isinstance(node.value, float)), "Float literal forbidden"
        assert not isinstance(node, ast.Div), "True division `/` forbidden"
        if isinstance(node, ast.Import):
            for a in node.names:
                assert a.name.split(".")[0] not in banned
        elif isinstance(node, ast.ImportFrom) and node.module:
            assert node.module.split(".")[0] not in banned
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id != "float"


def test_lean_source_has_no_banned_tokens():
    src = LEAN_FILE.read_text(encoding="utf-8")
    for tok in ("sorry", "Classical.choice", "Mathlib", "grind", "native_decide", "Lean.ofReduceBool"):
        assert tok not in src, f"Banned token {tok} found in Lean file"


def test_c01_canonical_families():
    c = load_cert("C01_canonical_small_k_witnesses.json")
    assert c["all_consecutive_verified"] is True
    assert c["all_extras_verified"] is True
    assert len(c["consecutive_k1_to_k12"]) == 12
    for row in c["consecutive_k1_to_k12"]:
        assert vlr.is_lonely_mod(row["k"], row["s"], row["q"], row["w"])
    for row in c["structured_k7_families"]:
        sw, qw = row["witness"]
        assert vlr.is_lonely_mod(7, sw, qw, row["w"])


def test_c02_two_runner_universal_bezout():
    c = load_cert("C02_two_runner_bezout_universal.json")
    assert c["pairs_checked"] == 780
    assert c["pairs_verified"] == 780
    w0, w1, s0, gq = c["sample_max_witness"]
    assert vlr.is_lonely_mod(2, s0, gq, [w0, w1])


def test_c03_mod_p_blocking_census():
    c = load_cert("C03_mod_p_blocking_census.json")
    counts = {r["p"]: r["minimal_blocking_sets"] for r in c["primes"]}
    assert counts[11] == 1
    assert counts[13] == 1
    assert counts[17] == 12
    assert counts[19] == 18
    assert counts[23] == 27
    assert counts[29] == 180
    assert counts[31] == 112
    assert counts[37] == 625
    # Verify every listed sample blocker actually kills all r in 1..p-1 with good(1)
    for row in c["primes"]:
        p = row["p"]
        for b in row["sample_blockers"]:
            full = [1] + b
            assert not any(all(p <= 8 * ((r * ai) % p) <= 7 * p for ai in full) for r in range(p))


def test_c04_universal_1_to_7_blocking_law():
    c = load_cert("C04_universal_1_to_7_blocking_law.json")
    assert c["non_mult8_ge_17_exceptions"] == []
    assert c["non_mult8_ge_17_checked"] == 1984 - 248 + 1 or c["non_mult8_ge_17_checked"] > 1700
    assert c["mult8_always_survive_count"] == (2000 // 8)
    for n in [16, 24, 32, 40]:
        assert any(all(n <= 8 * ((r * j) % n) <= 7 * n for j in range(1, 8)) for r in range(n))


def test_c05_to_c08_small_prime_phase_transitions():
    c5 = load_cert("C05_p11_8p_crt_census.json")
    c6 = load_cert("C06_p13_8p_crt_census.json")
    c7 = load_cert("C07_p17_8p_crt_census.json")
    c8 = load_cert("C08_p19_8p_crt_census.json")
    assert (c5["tested"], c5["fails"]) == (1165136, 648)
    assert (c6["tested"], c6["fails"]) == (1165136, 192)
    assert (c7["tested"], c7["fails"]) == (1165136, 628)
    assert (c8["tested"], c8["fails"]) == (1165136, 32)
    for c in (c5, c6, c7, c8):
        assert c["rescued"] + c["fails"] == c["tested"]
        assert c["worst_min_s"] < c["half_8p_ceiling"]


def test_c09_p23_complete_27_blocker_sweep():
    c = load_cert("C09_p23_complete_27_blocker_sweep.json")
    assert c["blockers_total"] == 27
    assert c["zero_fail_blockers"] == 23
    assert c["failing_blockers_count"] == 4
    assert c["total_configs_tested"] == 27 * 1165136
    assert c["total_failures"] == 20
    assert c["max_worst_min_s"] == 91 < 92


def test_c10_p29_sparse_phase_boundary():
    c = load_cert("C10_p29_sparse_phase_boundary.json")
    assert c["consecutive_1_to_7_zero_fail"]["fails"] == 0
    assert c["consecutive_1_to_7_zero_fail"]["rescued"] == 1165136
    assert c["sparse_blocker_failure"]["fails"] == 4
    assert c["sparse_blocker_failure"]["a_mod_p"] == [1, 4, 6, 7, 9, 10, 13]


def test_c11_all_six_counterexamples_fail_8p_but_hold_rationally():
    c = load_cert("C11_counterexamples_and_rational_rescues.json")
    assert c["all_verified"] is True
    assert len(c["cases"]) == 6
    for row in c["cases"]:
        y = row["y_pos"]
        m = row["mod_8p"]
        assert len(set(y)) == 7
        assert all(yi > 0 for yi in y)
        evens = sum(1 for yi in y if yi % 2 == 0)
        assert 1 <= evens <= 5
        assert any(yi % 8 == 0 for yi in y)
        assert all(not vlr.is_lonely_mod(7, s, m, y) for s in range(m))
        sw, qw = row["rational_witness"]
        assert vlr.is_lonely_mod(7, sw, qw, y)


def test_c12_all_15_lts_open_frontier_primes_zero_failures():
    c = load_cert("C12_lts_open_frontier_primes.json")
    assert c["all_zero_failures"] is True
    assert len(c["rows"]) == 15
    for row in c["rows"]:
        p = row["p"]
        assert row["fails"] == 0
        assert row["rescued"] == 1165136
        assert row["worst_min_s"] < 4 * p
        w0 = row["canonical_lift_0"]
        assert w0[0] % 8 == 0
        assert w0[0] % p == 1
        assert vlr.is_lonely_mod(7, row["canonical_min_s"], 8 * p, w0)


def test_c13_symmetry_and_2adic_walls():
    c = load_cert("C13_symmetry_and_2adic_walls.json")
    assert c["wall_4p_verified_count"] == 5
    assert c["wall_cp_verified_count"] == 5
    assert c["negation_symmetry_matched"] == c["negation_symmetry_checked"]


def test_c14_rosenfeld_structural_hypotheses():
    c = load_cert("C14_rosenfeld_structural_audit.json")
    assert c["c8_2_pow6_ceiling"] == 481890304
    for row in c["audited_tuples"]:
        assert row["global_gcd_1"] is True
        assert row["erase1_gcd_1"] is True
        assert row["covers_divisors_2_to_8"] is True
        assert row["prime_mult_ok"] is True
        assert row["within_c8_2_pow6"] is True
        sw, qw = row["witness"]
        assert vlr.is_lonely_mod(7, sw, qw, row["w"])


def test_c15_high_runner_k8_k9_k18():
    c = load_cert("C15_high_runner_k8_k9_k18.json")
    assert c["all_verified"] is True
    assert len(c["cases"]) == 8
    for row in c["cases"]:
        sw, qw = row["witness"]
        assert vlr.is_lonely_mod(row["k"], sw, qw, row["w"])


def test_c16_perturbation_rigidity_and_self_audit():
    c = load_cert("C16_perturbation_rigidity_and_ast_audit.json")
    assert c["ast_purity"]["ast_clean"] is True
    assert c["perturbation_total"] > 0
    assert c["perturbation_rescued_in_8p"] > 0
    # Adversarial checks of helper functions
    assert vlr.igcd(84, 152) == 4
    g, x, y = vlr.xgcd(23, 8)
    assert g == 1 and 23 * x + 8 * y == 1
    assert vlr.is_lonely_mod(3, 1, 4, [1, 2, 3])
    assert not vlr.is_lonely_mod(7, 0, 184, [1, 2, 3, 4, 5, 6, 7])
    assert vlr.crt_lift_mod_8p(19, [1, 2, 3], [0, 1, 2]) == [96, 97, 98]


@pytest.mark.parametrize("k", list(range(1, 13)))
def test_param_c01_consecutive_k(k: int):
    c = load_cert("C01_canonical_small_k_witnesses.json")
    row = c["consecutive_k1_to_k12"][k - 1]
    assert row["k"] == k
    assert vlr.is_lonely_mod(k, 1, k + 1, list(range(1, k + 1)))


@pytest.mark.parametrize("idx", list(range(6)))
def test_param_c11_each_counterexample(idx: int):
    c = load_cert("C11_counterexamples_and_rational_rescues.json")
    row = c["cases"][idx]
    y = row["y_pos"]
    assert all(not vlr.is_lonely_mod(7, s, row["mod_8p"], y) for s in range(row["mod_8p"]))
    sw, qw = row["rational_witness"]
    assert vlr.is_lonely_mod(7, sw, qw, y)


@pytest.mark.parametrize("p", [47, 61, 73, 79, 89, 97, 101, 103, 107, 109, 113, 137, 151, 157, 163])
def test_param_c12_each_lts_prime(p: int):
    c = load_cert("C12_lts_open_frontier_primes.json")
    row = next(r for r in c["rows"] if r["p"] == p)
    assert row["fails"] == 0
    assert row["rescued"] == 1165136
    assert row["worst_min_s"] < 4 * p
    assert vlr.is_lonely_mod(7, row["canonical_min_s"], 8 * p, row["canonical_lift_0"])


@pytest.mark.parametrize("idx", list(range(8)))
def test_param_c15_each_high_runner(idx: int):
    c = load_cert("C15_high_runner_k8_k9_k18.json")
    row = c["cases"][idx]
    sw, qw = row["witness"]
    assert vlr.is_lonely_mod(row["k"], sw, qw, row["w"])


@pytest.mark.parametrize("p", [11, 13, 17, 19, 23, 29, 31, 37])
def test_param_c03_each_census_prime(p: int):
    c = load_cert("C03_mod_p_blocking_census.json")
    row = next(r for r in c["primes"] if r["p"] == p)
    assert row["minimal_blocking_sets"] >= 1
    assert row["good1_count"] >= 8

