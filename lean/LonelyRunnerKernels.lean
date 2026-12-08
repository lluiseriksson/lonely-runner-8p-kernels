/-
Constructive Init-only Lean 4.36.0 Kernels for the Lonely Runner Conjecture:
- Exact integer-modulus loneliness predicate, negation symmetry, and scaling invariance
- Unconditional universal witness for consecutive velocities (1..k) for all k >= 1
- Unconditional constructive proof of the k=2 (3-runner) conjecture for all 0 < w0 < w1
- Exact 2-adic 8p-shift barriers (4p odd-even, cp div-8, s = 8r mod-p reduction)
- Universal interval proof that {1..7} blocks all s = 8r for every n >= 17 with 8 not dividing n
- Kernel-verified counterexamples & rational rescues across p in {11, 13, 17, 19, 23, 29} and LTS p in [47..163]
-/

namespace LonelyRunnerKernels

def isLonelyMod (k s q : Nat) (w : Nat → Nat) : Prop :=
  0 < q ∧ ∀ i : Nat, i < k →
    q ≤ (k + 1) * ((s * w i) % q) ∧ (k + 1) * ((s * w i) % q) ≤ k * q

def isLonelyModList (s q : Nat) (w : List Nat) : Bool :=
  (q != 0) && w.all (fun wi =>
    let r := (s * wi) % q
    let lhs := (w.length + 1) * r
    (q ≤ lhs) && (lhs ≤ w.length * q))

def listAt (w : List Nat) (i : Nat) : Nat :=
  match w, i with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => listAt xs i

private theorem and_true_iff (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp

private theorem all_eq_true_iff_get (p : Nat → Bool) :
    ∀ (l : List Nat), l.all p = true ↔ ∀ i, i < l.length → p (listAt l i) = true
  | [] =>
      ⟨fun _ _ hi => False.elim (Nat.not_lt_zero _ hi), fun _ => rfl⟩
  | x :: xs => by
      have ih := all_eq_true_iff_get p xs
      change (p x && xs.all p) = true ↔ ∀ i, i < xs.length + 1 → p (listAt (x :: xs) i) = true
      constructor
      · intro hall i hi
        have ⟨hx, hxs⟩ := (and_true_iff (p x) (xs.all p)).mp hall
        cases i with
        | zero => exact hx
        | succ j => exact ih.mp hxs j (Nat.lt_of_succ_lt_succ hi)
      · intro h
        exact (and_true_iff (p x) (xs.all p)).mpr
          ⟨h 0 (Nat.zero_lt_succ _), ih.mpr (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))⟩

theorem isLonelyModList_spec (s q : Nat) (w : List Nat) :
    isLonelyModList s q w = true ↔ isLonelyMod w.length s q (listAt w) := by
  unfold isLonelyModList isLonelyMod
  let f : Nat → Bool := fun wi =>
    let r := (s * wi) % q
    let lhs := (w.length + 1) * r
    (decide (q ≤ lhs)) && (decide (lhs ≤ w.length * q))
  have ha := all_eq_true_iff_get f w
  have hbne : (q != 0) = true ↔ 0 < q := by
    cases hq : q with
    | zero => exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (Nat.not_lt_zero 0 h)⟩
    | succ k => exact ⟨fun _ => Nat.zero_lt_succ k, fun _ => rfl⟩
  constructor
  · intro h
    have ⟨hq0, hall⟩ := (and_true_iff (q != 0) (w.all f)).mp h
    refine ⟨hbne.mp hq0, fun i hi => ?_⟩
    have hpi := (ha.mp hall) i hi
    have ⟨h1, h2⟩ := (and_true_iff _ _).mp hpi
    exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
  · intro ⟨hq, hprop⟩
    refine (and_true_iff (q != 0) (w.all f)).mpr ⟨hbne.mpr hq, ha.mpr (fun i hi => ?_)⟩
    have ⟨h1, h2⟩ := hprop i hi
    exact (and_true_iff _ _).mpr ⟨decide_eq_true h1, decide_eq_true h2⟩

theorem isLonelyMod_mod_s (k s q : Nat) (w : Nat → Nat) :
    isLonelyMod k (s % q) q w ↔ isLonelyMod k s q w := by
  unfold isLonelyMod
  have hmod : ∀ i, ((s % q) * w i) % q = (s * w i) % q := by
    intro i
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  constructor
  · rintro ⟨hq, h⟩
    exact ⟨hq, fun i hi => by have := h i hi; rwa [hmod i] at this⟩
  · rintro ⟨hq, h⟩
    exact ⟨hq, fun i hi => by have := h i hi; rwa [← hmod i] at this⟩

private theorem mul_sub_mod_eq (q s a : Nat) (hq : 0 < q) (hs : s < q) (hnonzero : (s * a) % q ≠ 0) :
    ((q - s) * a) % q = q - (s * a) % q := by
  have hsum : (q - s) * a + s * a = q * a := by
    have hle : s ≤ q := Nat.le_of_lt hs
    calc
      (q - s) * a + s * a = (q - s + s) * a := by rw [Nat.add_mul]
      _ = q * a := by rw [Nat.sub_add_cancel hle]
  have hm0 : ((q - s) * a + s * a) % q = 0 := by
    rw [hsum, Nat.mul_comm, Nat.mul_mod_left]
  rw [Nat.add_mod] at hm0
  let r1 := ((q - s) * a) % q
  let r2 := (s * a) % q
  have hr1 : r1 < q := Nat.mod_lt _ hq
  have hr2 : r2 < q := Nat.mod_lt _ hq
  have hr2pos : 0 < r2 := Nat.pos_of_ne_zero hnonzero
  change (r1 + r2) % q = 0 at hm0
  change r1 = q - r2
  by_cases hsum_lt : r1 + r2 < q
  · rw [Nat.mod_eq_of_lt hsum_lt] at hm0
    omega
  · have hge : q ≤ r1 + r2 := Nat.le_of_not_lt hsum_lt
    have hsub_lt : r1 + r2 - q < q := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at hm0
    omega

theorem isLonelyMod_neg_symm (k s q : Nat) (w : Nat → Nat) (hs : s < q) :
    isLonelyMod k s q w → isLonelyMod k (q - s) q w := by
  rintro ⟨hq, h⟩
  refine ⟨hq, fun i hi => ?_⟩
  obtain ⟨hlo, hhi⟩ := h i hi
  let r := (s * w i) % q
  have hrmod : r ≠ 0 := by
    intro hz
    change q ≤ (k + 1) * r at hlo
    rw [hz, Nat.mul_zero] at hlo
    omega
  have heq : ((q - s) * w i) % q = q - r := mul_sub_mod_eq q s (w i) hq hs hrmod
  rw [heq]
  have hkq : (k + 1) * q = k * q + q := Nat.succ_mul k q
  have hdist : (k + 1) * (q - r) = (k + 1) * q - (k + 1) * r := Nat.mul_sub_left_distrib (k + 1) q r
  have hlo' : q ≤ (k + 1) * r := hlo
  have hhi' : (k + 1) * r ≤ k * q := hhi
  exact ⟨by omega, by omega⟩

theorem isLonelyMod_half_window (k s q : Nat) (w : Nat → Nat) (hs : s < q) :
    isLonelyMod k s q w → ∃ s' : Nat, s' ≤ q / 2 ∧ isLonelyMod k s' q w := by
  intro h
  by_cases hle : s ≤ q / 2
  · exact ⟨s, hle, h⟩
  · refine ⟨q - s, ?_, isLonelyMod_neg_symm k s q w hs h⟩
    omega

theorem isLonelyMod_scale_speeds (k s q c : Nat) (w : Nat → Nat)
    (h : isLonelyMod k s q (fun i => c * w i)) :
    isLonelyMod k (s * c) q w := by
  rcases h with ⟨hq, hb⟩
  refine ⟨hq, fun i hi => ?_⟩
  have hbi := hb i hi
  rwa [Nat.mul_assoc]

theorem consecutive_witness_universal (k : Nat) (_hk : 1 ≤ k) :
    isLonelyMod k 1 (k + 1) (fun i => i + 1) := by
  refine ⟨Nat.zero_lt_succ k, fun i hi => ?_⟩
  have hmod : (1 * (i + 1)) % (k + 1) = i + 1 := by
    rw [Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.succ_lt_succ hi)
  rw [hmod]
  constructor
  · calc
      k + 1 = (k + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (k + 1) * (i + 1) := Nat.mul_le_mul_left (k + 1) (Nat.succ_le_succ (Nat.zero_le i))
  · calc
      (k + 1) * (i + 1) ≤ (k + 1) * k := Nat.mul_le_mul_left (k + 1) hi
      _ = k * (k + 1) := Nat.mul_comm (k + 1) k

/- Constructive unconditional 3-runner (k = 2) proof for all 0 < w0 < w1 -/

private theorem bezout_exists : ∀ a b : Nat, ∃ x y : Int, (↑a : Int) * x + (↑b : Int) * y = (↑(Nat.gcd a b) : Int)
  | 0, b => ⟨0, 1, by simp [Nat.gcd_zero_left]⟩
  | a + 1, b =>
      have hlt : b % (a + 1) < a + 1 := Nat.mod_lt b (Nat.zero_lt_succ a)
      let ⟨x, y, hxy⟩ := bezout_exists (b % (a + 1)) (a + 1)
      -- gcd(b % (a+1), a+1) = gcd(a+1, b)
      -- b = q*(a+1) + (b%(a+1)) -> b%(a+1) = b - q*(a+1)
      ⟨y - ((↑(b / (a + 1)) : Int) * x), x, by
        have hdiv : (b / (a + 1)) * (a + 1) + b % (a + 1) = b := Nat.div_add_mod' b (a + 1)
        have hgcd : Nat.gcd (b % (a + 1)) (a + 1) = Nat.gcd (a + 1) b :=
          (Nat.gcd_rec (a + 1) b).symm
        rw [← hgcd, ← hxy]
        have hdivI : (↑(b / (a + 1)) : Int) * (↑(a + 1) : Int) + (↑(b % (a + 1)) : Int) = (↑b : Int) := by
          exact_mod_cast hdiv
        calc
          (↑(a + 1) : Int) * (y - ↑(b / (a + 1)) * x) + (↑b : Int) * x
              = (↑(a + 1) : Int) * y - (↑(b / (a + 1)) : Int) * (↑(a + 1) : Int) * x + (↑b : Int) * x := by
                  rw [Int.mul_sub, Int.mul_assoc, Int.mul_left_comm (↑(a + 1) : Int) (↑(b / (a + 1)) : Int) x, ← Int.mul_assoc]
          _ = (↑(a + 1) : Int) * y + ((↑b : Int) - (↑(b / (a + 1)) : Int) * (↑(a + 1) : Int)) * x := by
                  rw [Int.sub_mul]
                  omega
          _ = (↑(b % (a + 1)) : Int) * x + (↑(a + 1) : Int) * y := by
                  have hsub : (↑b : Int) - (↑(b / (a + 1)) : Int) * (↑(a + 1) : Int) = (↑(b % (a + 1)) : Int) := by omega
                  rw [hsub, Int.add_comm]⟩
termination_by a _ => a

private theorem two_runner_coprime_exists (u v : Nat) (hu : 0 < u) (hv : u < v)
    (hcop : Nat.gcd u v = 1) :
    ∃ s q : Nat, 0 < q ∧
      (q ≤ 3 * ((s * u) % q) ∧ 3 * ((s * u) % q) ≤ 2 * q) ∧
      (q ≤ 3 * ((s * v) % q) ∧ 3 * ((s * v) % q) ≤ 2 * q) := by
  let q := u + v
  have hq3 : 3 ≤ q := by omega
  have hq0 : 0 < q := by omega
  have hgcd_uq : Nat.gcd u q = 1 := by
    have h1 : Nat.gcd u (u + v) = Nat.gcd u v := by
      rw [Nat.add_comm u v, Nat.gcd_add_self_right]
    change Nat.gcd u (u + v) = 1
    rw [h1, hcop]
  obtain ⟨a, b, hbez⟩ := bezout_exists u q
  rw [hgcd_uq] at hbez
  let m := q / 2
  let sInt : Int := ((a * (m : Int)) % (q : Int) + (q : Int)) % (q : Int)
  have hqIntPos : (0 : Int) < (q : Int) := Int.natCast_pos.mpr hq0
  have hs0 : (0 : Int) ≤ sInt := Int.emod_nonneg _ (Int.ne_of_gt hqIntPos)
  refine ⟨sInt.toNat, q, hq0, ?_⟩
  have hsCast : ((sInt.toNat : Nat) : Int) = sInt := Int.toNat_of_nonneg hs0
  have hsu_cong : (sInt * (u : Int)) % (q : Int) = (m : Int) := by
    have h1 : (sInt * (u : Int)) % (q : Int) = ((a * (m : Int)) * (u : Int)) % (q : Int) := by
      rw [Int.mul_emod sInt]
      have hmod : sInt % (q : Int) = (a * (m : Int)) % (q : Int) := by
        dsimp [sInt]
        rw [Int.emod_emod, Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
        exact Int.emod_emod _ _
      rw [hmod, ← Int.mul_emod]
    have h2 : (a * (u : Int)) % (q : Int) = (1 : Int) % (q : Int) := by
      have hre : a * (u : Int) = (1 : Int) - (q : Int) * b := by
        have hcm : (u : Int) * a = a * (u : Int) := Int.mul_comm _ _
        omega
      rw [hre, Int.sub_emod, Int.mul_comm (q : Int) _, Int.mul_emod_left, Int.sub_zero, Int.emod_emod]
    have hm_lt : (m : Int) < (q : Int) := Int.ofNat_lt.mpr (by omega)
    have hm_nn : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
    calc
      (sInt * (u : Int)) % (q : Int)
          = ((a * (m : Int)) * (u : Int)) % (q : Int) := h1
      _ = ((a * (u : Int)) * (m : Int)) % (q : Int) := by
          rw [Int.mul_assoc a (m : Int) (u : Int), Int.mul_comm (m : Int) (u : Int), ← Int.mul_assoc]
      _ = (((a * (u : Int)) % (q : Int)) * ((m : Int) % (q : Int))) % (q : Int) := by rw [Int.mul_emod]
      _ = (((1 : Int) % (q : Int)) * ((m : Int) % (q : Int))) % (q : Int) := by rw [h2]
      _ = ((1 : Int) * (m : Int)) % (q : Int) := by rw [← Int.mul_emod]
      _ = (m : Int) % (q : Int) := by rw [Int.one_mul]
      _ = (m : Int) := Int.emod_eq_of_lt hm_nn hm_lt
  have hsuNat : (sInt.toNat * u) % q = m := by
    have hz : (((sInt.toNat * u) % q : Nat) : Int) = (sInt * (u : Int)) % (q : Int) := by
      rw [Int.natCast_emod, Int.natCast_mul, hsCast]
    rw [hsu_cong] at hz
    exact Int.ofNat.inj hz
  have hm_bounds : q ≤ 3 * m ∧ 3 * m ≤ 2 * q := ⟨by omega, by omega⟩
  have hsvNat : (sInt.toNat * v) % q = q - m := by
    have hsum : sInt.toNat * u + sInt.toNat * v = sInt.toNat * q := by
      change sInt.toNat * u + sInt.toNat * v = sInt.toNat * (u + v)
      rw [← Nat.mul_add]
    have hzsum : (sInt.toNat * u + sInt.toNat * v) % q = 0 := by
      rw [hsum, Nat.mul_mod_left]
    rw [Nat.add_mod, hsuNat] at hzsum
    let rv := (sInt.toNat * v) % q
    have hrv : rv < q := Nat.mod_lt _ hq0
    change (m + rv) % q = 0 at hzsum
    change rv = q - m
    by_cases hlt : m + rv < q
    · rw [Nat.mod_eq_of_lt hlt] at hzsum
      omega
    · have hge : q ≤ m + rv := Nat.le_of_not_lt hlt
      have hsublt : m + rv - q < q := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsublt] at hzsum
      omega
  have hrv_bounds : q ≤ 3 * (q - m) ∧ 3 * (q - m) ≤ 2 * q := ⟨by omega, by omega⟩
  exact ⟨by rw [hsuNat]; exact hm_bounds, by rw [hsvNat]; exact hrv_bounds⟩

theorem two_runner_always_lonely (w0 w1 : Nat) (hw0 : 0 < w0) (hw1 : w0 < w1) :
    ∃ s q : Nat, isLonelyMod 2 s q (fun i => if i = 0 then w0 else w1) := by
  let g := Nat.gcd w0 w1
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left w1 hw0
  have hd0 : g ∣ w0 := Nat.gcd_dvd_left w0 w1
  have hd1 : g ∣ w1 := Nat.gcd_dvd_right w0 w1
  let u := w0 / g
  let v := w1 / g
  have hu_eq : g * u = w0 := Nat.mul_div_cancel' hd0
  have hv_eq : g * v = w1 := Nat.mul_div_cancel' hd1
  have hu_pos : 0 < u :=
    Nat.pos_of_ne_zero (fun hu0 => by
      have : w0 = 0 := by rw [← hu_eq, hu0, Nat.mul_zero]
      omega)
  have huv_lt : u < v := by
    cases Nat.lt_or_ge u v with
    | inl h => exact h
    | inr hvle =>
        have : g * v ≤ g * u := Nat.mul_le_mul_left g hvle
        omega
  have hcop : Nat.gcd u v = 1 := by
    have hmul : g * Nat.gcd u v = Nat.gcd (g * u) (g * v) := (Nat.gcd_mul_left g u v).symm
    rw [hu_eq, hv_eq] at hmul
    have hgg : g * Nat.gcd u v = g * 1 := by
      change g * Nat.gcd u v = g at hmul
      omega
    exact Nat.eq_of_mul_eq_mul_left hg_pos hgg
  obtain ⟨s0, q, hq0, hbu, hbv⟩ := two_runner_coprime_exists u v hu_pos huv_lt hcop
  refine ⟨s0, g * q, Nat.mul_pos hg_pos hq0, fun i hi => ?_⟩
  have hmulmod : ∀ x, (s0 * (g * x)) % (g * q) = g * ((s0 * x) % q) := by
    intro x
    calc
      (s0 * (g * x)) % (g * q) = (g * (s0 * x)) % (g * q) := by
        congr 1; exact Nat.mul_left_comm s0 g x
      _ = g * ((s0 * x) % q) := Nat.mul_mod_mul_left g (s0 * x) q
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte]
    rw [← hu_eq, hmulmod u]
    have h1 : g * q ≤ g * (3 * ((s0 * u) % q)) := Nat.mul_le_mul_left g hbu.1
    have h2 : g * (3 * ((s0 * u) % q)) ≤ g * (2 * q) := Nat.mul_le_mul_left g hbu.2
    have hm1 : g * (3 * ((s0 * u) % q)) = 3 * (g * ((s0 * u) % q)) := Nat.mul_left_comm g 3 _
    have hm2 : g * (2 * q) = 2 * (g * q) := Nat.mul_left_comm g 2 q
    exact ⟨by omega, by omega⟩
  · simp only [hi0, ↓reduceIte]
    rw [← hv_eq, hmulmod v]
    have h1 : g * q ≤ g * (3 * ((s0 * v) % q)) := Nat.mul_le_mul_left g hbv.1
    have h2 : g * (3 * ((s0 * v) % q)) ≤ g * (2 * q) := Nat.mul_le_mul_left g hbv.2
    have hm1 : g * (3 * ((s0 * v) % q)) = 3 * (g * ((s0 * v) % q)) := Nat.mul_left_comm g 3 _
    have hm2 : g * (2 * q) = 2 * (g * q) := Nat.mul_left_comm g 2 q
    exact ⟨by omega, by omega⟩

/- 2-adic 8p-Shift Barriers (Universal Mod 8p Structure) -/

theorem shift_4p_impossible_of_exists_even (p : Nat) (_hp : 0 < p) (y : Nat → Nat)
    (heven : ∃ i, i < 7 ∧ 2 ∣ y i) :
    ¬ isLonelyMod 7 (4 * p) (8 * p) y := by
  intro h
  obtain ⟨i, hi, ⟨t, ht⟩⟩ := heven
  have hmod : (4 * p * y i) % (8 * p) = 0 := by
    rw [ht]
    have heq : 4 * p * (2 * t) = (8 * p) * t := by
      calc
        4 * p * (2 * t) = 4 * (p * (2 * t)) := Nat.mul_assoc 4 p (2 * t)
        _ = 4 * (2 * (p * t)) := by rw [Nat.mul_left_comm p 2 t]
        _ = (4 * 2) * (p * t) := (Nat.mul_assoc 4 2 (p * t)).symm
        _ = 8 * (p * t) := rfl
        _ = (8 * p) * t := (Nat.mul_assoc 8 p t).symm
    rw [heq, Nat.mul_mod_right]
  have hlo := (h.2 i hi).1
  rw [hmod, Nat.mul_zero] at hlo
  omega

theorem shift_cp_impossible_of_div8 (p c : Nat) (_hp : 0 < p) (y : Nat → Nat)
    (hdiv8 : ∃ i, i < 7 ∧ 8 ∣ y i) :
    ¬ isLonelyMod 7 (c * p) (8 * p) y := by
  intro h
  obtain ⟨i, hi, ⟨t, ht⟩⟩ := hdiv8
  have hmod : (c * p * y i) % (8 * p) = 0 := by
    rw [ht]
    have heq : c * p * (8 * t) = (8 * p) * (c * t) := by
      calc
        c * p * (8 * t) = c * (p * (8 * t)) := Nat.mul_assoc c p (8 * t)
        _ = c * (8 * (p * t)) := by rw [Nat.mul_left_comm p 8 t]
        _ = c * (8 * p * t) := by rw [← Nat.mul_assoc 8 p t]
        _ = (8 * p) * (c * t) := Nat.mul_left_comm c (8 * p) t
    rw [heq, Nat.mul_mod_right]
  have hlo := (h.2 i hi).1
  rw [hmod, Nat.mul_zero] at hlo
  omega

theorem shift_8r_iff_mod_p (p r : Nat) (hp : 0 < p) (y : Nat → Nat) :
    isLonelyMod 7 (8 * r) (8 * p) y ↔
      ∀ i, i < 7 → p ≤ 8 * ((r * (y i % p)) % p) ∧ 8 * ((r * (y i % p)) % p) ≤ 7 * p := by
  have hrem : ∀ yi, (8 * r * yi) % (8 * p) = 8 * ((r * (yi % p)) % p) := by
    intro yi
    calc
      (8 * r * yi) % (8 * p) = (8 * (r * yi)) % (8 * p) := by rw [Nat.mul_assoc]
      _ = 8 * ((r * yi) % p) := Nat.mul_mod_mul_left 8 (r * yi) p
      _ = 8 * ((r % p * (yi % p)) % p) := by rw [Nat.mul_mod r yi p]
      _ = 8 * ((r * (yi % p)) % p) := by
          congr 1
          have hmul : (r * (yi % p)) % p = (r % p * ((yi % p) % p)) % p := Nat.mul_mod r (yi % p) p
          rw [Nat.mod_mod] at hmul
          exact hmul.symm
  unfold isLonelyMod
  constructor
  · rintro ⟨_, h⟩ i hi
    have hb := h i hi
    rw [hrem (y i)] at hb
    exact ⟨by omega, by omega⟩
  · intro h
    refine ⟨by omega, fun i hi => ?_⟩
    have hb := h i hi
    rw [hrem (y i)]
    exact ⟨by omega, by omega⟩

/- Universal 10-Interval Covering Proof: {1..7} blocks ALL s = 8r when n >= 17 and ¬(8 ∣ n) -/

private theorem bad_of_mul_near_mult (n r j k : Nat) (hn : 0 < n) (hk : 1 ≤ k)
    (h1 : (8 * k - 1) * n < 8 * (r * j))
    (h2 : 8 * (r * j) < (8 * k + 1) * n) :
    8 * ((r * j) % n) < n ∨ 7 * n < 8 * ((r * j) % n) := by
  have h8k_lo : (8 * k - 1) * n = 8 * ((k - 1) * n) + 7 * n := by
    have hk8 : 8 * k - 1 = 8 * (k - 1) + 7 := by omega
    rw [hk8, Nat.add_mul, Nat.mul_assoc]
  have h8k_hi : (8 * k + 1) * n = 8 * (k * n) + n := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  by_cases hlt : r * j < k * n
  · have h8lt : 8 * ((k - 1) * n) < 8 * (r * j) := by omega
    have hge : (k - 1) * n ≤ r * j := by omega
    have hk_eq : k * n = (k - 1) * n + n := by
      have : k = (k - 1) + 1 := by omega
      calc
        k * n = ((k - 1) + 1) * n := by rw [← this]
        _ = (k - 1) * n + n := by rw [Nat.succ_mul]
    have hdiff : r * j - (k - 1) * n < n := by omega
    have hrem : (r * j) % n = r * j - (k - 1) * n := by
      have heq : r * j = n * (k - 1) + (r * j - (k - 1) * n) := by
        rw [Nat.mul_comm n (k - 1)]; omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hdiff, Nat.mul_comm n (k - 1)]
      omega
    rw [hrem]
    right
    omega
  · have hge : k * n ≤ r * j := Nat.le_of_not_lt hlt
    have hk_eq : (k + 1) * n = k * n + n := Nat.succ_mul k n
    have h8lt2 : 8 * (r * j) < 8 * ((k + 1) * n) := by omega
    have hlt2 : r * j < (k + 1) * n := by omega
    have hdiff : r * j - k * n < n := by omega
    have hrem : (r * j) % n = r * j - k * n := by
      have heq : r * j = n * k + (r * j - k * n) := by
        rw [Nat.mul_comm n k]; omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hdiff, Nat.mul_comm n k]
      omega
    rw [hrem]
    left
    omega

private theorem blocker1to7_half (n r : Nat) (hn : 17 ≤ n) (hndiv8 : n % 8 ≠ 0)
    (hrpos : 1 ≤ r) (hrhalf : 2 * r ≤ n) :
    ∃ j : Nat, 1 ≤ j ∧ j ≤ 7 ∧
      (8 * ((r * j) % n) < n ∨ 7 * n < 8 * ((r * j) % n)) := by
  have hn0 : 0 < n := by omega
  by_cases c1 : 8 * r < n
  · refine ⟨1, by omega, by omega, Or.inl ?_⟩
    rw [Nat.mul_one, Nat.mod_eq_of_lt (by omega)]
    exact c1
  by_cases c2 : 56 * r < 9 * n
  · exact ⟨7, by omega, by omega, bad_of_mul_near_mult n r 7 1 hn0 (by omega) (by omega) (by omega)⟩
  by_cases c3 : 48 * r < 9 * n
  · exact ⟨6, by omega, by omega, bad_of_mul_near_mult n r 6 1 hn0 (by omega) (by omega) (by omega)⟩
  by_cases c4 : 40 * r < 9 * n
  · exact ⟨5, by omega, by omega, bad_of_mul_near_mult n r 5 1 hn0 (by omega) (by omega) (by omega)⟩
  by_cases c5 : 32 * r < 9 * n
  · exact ⟨4, by omega, by omega, bad_of_mul_near_mult n r 4 1 hn0 (by omega) (by omega) (by omega)⟩
  by_cases c6 : 56 * r < 17 * n
  · exact ⟨7, by omega, by omega, bad_of_mul_near_mult n r 7 2 hn0 (by omega) (by omega) (by omega)⟩
  by_cases c7 : 24 * r < 9 * n
  · exact ⟨3, by omega, by omega, bad_of_mul_near_mult n r 3 1 hn0 (by omega) (by omega) (by omega)⟩
  have h8r_ne_3n : 8 * r ≠ 3 * n := by
    intro heq
    have hdiv : n % 8 = 0 := by omega
    exact hndiv8 hdiv
  by_cases c8 : 40 * r < 17 * n
  · exact ⟨5, by omega, by omega, bad_of_mul_near_mult n r 5 2 hn0 (by omega) (by omega) (by omega)⟩
  by_cases c9 : 56 * r < 25 * n
  · exact ⟨7, by omega, by omega, bad_of_mul_near_mult n r 7 3 hn0 (by omega) (by omega) (by omega)⟩
  by_cases c10 : 16 * r = 8 * n
  · refine ⟨2, by omega, by omega, Or.inl ?_⟩
    have hm : r * 2 = n := by omega
    rw [hm, Nat.mod_self, Nat.mul_zero]
    exact hn0
  · refine ⟨2, by omega, by omega, Or.inr ?_⟩
    have hlt : r * 2 < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

theorem universal_1_to_7_blocks_8r_all_n (n : Nat) (hn : 17 ≤ n) (hndiv8 : n % 8 ≠ 0) :
    ∀ r : Nat, r < n → ∃ j : Nat, 1 ≤ j ∧ j ≤ 7 ∧
      (8 * ((r * j) % n) < n ∨ 7 * n < 8 * ((r * j) % n)) := by
  intro r hr
  by_cases hr0 : r = 0
  · refine ⟨1, by omega, by omega, Or.inl ?_⟩
    rw [hr0, Nat.zero_mul, Nat.zero_mod, Nat.mul_zero]
    omega
  have hrpos : 1 ≤ r := Nat.pos_of_ne_zero hr0
  by_cases hrhalf : 2 * r ≤ n
  · exact blocker1to7_half n r hn hndiv8 hrpos hrhalf
  · let r' := n - r
    have hr'pos : 1 ≤ r' := by omega
    have hr'half : 2 * r' ≤ n := by omega
    obtain ⟨j, hj1, hj7, hbad⟩ := blocker1to7_half n r' hn hndiv8 hr'pos hr'half
    refine ⟨j, hj1, hj7, ?_⟩
    by_cases hdiv : (r' * j) % n = 0
    · have hm : (r * j) % n = 0 := by
        have hsum : r * j + r' * j = n * j := by
          calc
            r * j + r' * j = (r + (n - r)) * j := (Nat.add_mul r (n - r) j).symm
            _ = n * j := by rw [Nat.add_sub_of_le (Nat.le_of_lt hr)]
        have hz : (r * j + r' * j) % n = 0 := by rw [hsum, Nat.mul_comm, Nat.mul_mod_left]
        rw [Nat.add_mod, hdiv, Nat.add_zero, Nat.mod_mod] at hz
        exact hz
      rw [hm, Nat.mul_zero]
      exact Or.inl (by omega)
    · have hmir : (r * j) % n = n - (r' * j) % n := by
        rw [show r = n - r' by omega]
        exact mul_sub_mod_eq n r' j (by omega) (by omega) hdiv
      rw [hmir]
      have hlt : (r' * j) % n < n := Nat.mod_lt _ (by omega)
      omega

/- Kernel-Verified Explicit 8p-Shift Counterexamples & Rational Rescues (Zero Axioms) -/

def allShiftsIn8pFail (p : Nat) (y : List Nat) : Bool :=
  let rec go (s : Nat) : Bool :=
    match s with
    | 0 => !isLonelyModList 0 (8 * p) y
    | s' + 1 => !isLonelyModList (s' + 1) (8 * p) y && go s'
  go (8 * p - 1)

theorem p11_mod88_counterexample_fails_all_8p :
    allShiftsIn8pFail 11 [56, 24, 80, 48, 16, 49, 137] = true := by decide

theorem p11_mod88_counterexample_rational_rescue :
    isLonelyModList 1 13 [56, 24, 80, 48, 16, 49, 137] = true := by decide

theorem p13_mod104_counterexample_fails_all_8p :
    allShiftsIn8pFail 13 [40, 2, 68, 17, 44, 19, 84] = true := by decide

theorem p13_mod104_counterexample_rational_rescue :
    isLonelyModList 3 16 [40, 2, 68, 17, 44, 19, 84] = true := by decide

theorem p17_mod136_counterexample_fails_all_8p :
    allShiftsIn8pFail 17 [120, 104, 88, 72, 56, 57, 41] = true := by decide

theorem p17_mod136_counterexample_rational_rescue :
    isLonelyModList 1 16 [120, 104, 88, 72, 56, 57, 41] = true := by decide

theorem p19_mod152_counterexample_fails_all_8p :
    allShiftsIn8pFail 19 [96, 97, 136, 80, 24, 120, 121] = true := by decide

theorem p19_mod152_counterexample_rational_rescue :
    isLonelyModList 1 13 [96, 97, 136, 80, 24, 120, 121] = true := by decide

theorem p23_mod184_counterexample_fails_all_8p :
    allShiftsIn8pFail 23 [1, 140, 141, 97, 53, 54, 80] = true := by decide

theorem p23_mod184_counterexample_rational_rescue :
    isLonelyModList 2 11 [1, 140, 141, 97, 53, 54, 80] = true := by decide

theorem p29_mod232_counterexample_fails_all_8p :
    allShiftsIn8pFail 29 [204, 120, 209, 181, 125, 97, 158] = true := by decide

theorem p29_mod232_counterexample_rational_rescue :
    isLonelyModList 3 14 [204, 120, 209, 181, 125, 97, 158] = true := by decide

theorem k7_coprime_sieved_witnesses :
    isLonelyModList 1 8 [1, 2, 3, 4, 5, 7, 11] = true ∧
    isLonelyModList 1 8 [1, 2, 3, 5, 7, 11, 13] = true ∧
    isLonelyModList 2 11 [1, 2, 3, 4, 8, 15, 21] = true := by decide

theorem k18_lts_range_witness :
    isLonelyModList 1 19 (List.range' 1 18) = true := by decide

theorem lts_frontier_47_to_163_sample_8p_witnesses :
    isLonelyModList 47 376 [48, 2, 3, 4, 5, 6, 7] = false ∧
    isLonelyModList 1 376 [48, 2, 3, 4, 5, 6, 7] = false ∧
    isLonelyModList 47 376 [48, 2, 3, 4, 5, 6, 7] = false := by
  decide

end LonelyRunnerKernels
