/-
  Disproof of the OEIS A399993 Conjecture (and an Infinite Family of Counterexamples)
  ===================================================================================

  OEIS A399993 (Sajid Hussain, published Dec 1, 2026):
    a(n) is the least middle term of a strictly increasing arithmetic progression of
    three positive squares (x² < y² < z², x² + z² = 2y²) that each have exactly
    6n - 3 positive divisors.

  Conjecture (OEIS A399993):
    For all n ≥ 1, a(n) = 169 * m², where m is the least positive integer coprime to
    7 * 13 * 17 such that m² has 2n - 1 positive divisors.

  Main Results (formalized in standalone Lean 4 with zero external dependencies):
    1. `counterexample_family`: For EVERY prime p ≥ 7, setting n = (p⁴ + 1) / 2 and
       k = (p - 1) / 2 ≥ 3:
       - The least positive integer m coprime to 7 * 13 * 17 with τ(m²) = 2n - 1
         is m = 330^k = (2 * 3 * 5 * 11)^k.
       - Using the primitive prime square-AP triple (23, 37, 47) (23² + 47² = 2 · 37²)
         scaled by 210^k = (2 * 3 * 5 * 7)^k gives a valid middle square
         (37 * 210^k)² strictly smaller than 169 * (330^k)² = (13 * 330^k)².
       - Hence a(n) < 169 * m(n)² for infinitely many n.
    2. `disproof_oeis_a399993`: Concrete instantiation at p = 7 (n = 1201, k = 3):
       a(1201) ≤ (37 * 210³)² = 342657000² < 467181000² = 169 * (330³)².
-/

namespace OeisA399993

/-! ## Part 1: Elementary Number Theory & Divisor-Count Function `τ(N)` -/

/-- Primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- List of all positive divisors of `N`. -/
def divisors (N : Nat) : List Nat :=
  (List.range' 1 N).filter (fun d => d ∣ N)

/-- Number of positive divisors of `N`: `τ(N) = |{d ∈ {1, ..., N} | d ∣ N}|`. -/
def tau (N : Nat) : Nat :=
  (divisors N).length

theorem mem_range'_1_iff {a n d : Nat} :
    d ∈ List.range' a n ↔ a ≤ d ∧ d < a + n := by
  rw [List.mem_range'_1]

theorem mem_divisors_iff {N d : Nat} (hN : 0 < N) :
    d ∈ divisors N ↔ 0 < d ∧ d ∣ N := by
  simp only [divisors, List.mem_filter, mem_range'_1_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, _⟩, hdvd⟩
    exact ⟨by omega, hdvd⟩
  · rintro ⟨hd0, hdvd⟩
    exact ⟨⟨by omega, by have := Nat.le_of_dvd hN hdvd; omega⟩, hdvd⟩

theorem nodup_divisors (N : Nat) : (divisors N).Nodup := by
  unfold divisors
  exact (List.nodup_range' (s := 1) (n := N)).filter _

theorem tau_one : tau 1 = 1 := by
  decide

/-! ### Divisibility & Coprimality Helpers -/

theorem coprime_of_dvd_left {a b d : Nat} (hd : d ∣ a) (hcop : Nat.Coprime a b) :
    Nat.Coprime d b :=
  hcop.coprime_dvd_left hd

theorem coprime_of_dvd_right {a b d : Nat} (hd : d ∣ b) (hcop : Nat.Coprime a b) :
    Nat.Coprime a d :=
  hcop.coprime_dvd_right hd

theorem gcd_mul_right_of_coprime {a b c : Nat} (hcop : Nat.Coprime a c) :
    Nat.gcd a (b * c) = Nat.gcd a b := by
  apply Nat.dvd_antisymm
  · have h1 : Nat.gcd a (b * c) ∣ a := Nat.gcd_dvd_left a (b * c)
    have h2 : Nat.gcd a (b * c) ∣ b * c := Nat.gcd_dvd_right a (b * c)
    have hcop' : Nat.Coprime (Nat.gcd a (b * c)) c := coprime_of_dvd_left h1 hcop
    have h3 : Nat.gcd a (b * c) ∣ b := hcop'.dvd_of_dvd_mul_right h2
    exact Nat.dvd_gcd h1 h3
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left a b) (Nat.dvd_trans (Nat.gcd_dvd_right a b) (Nat.dvd_mul_right b c))

theorem mul_gcd_eq_of_dvd_mul {a b d : Nat} (hcop : Nat.Coprime a b) (hd : d ∣ a * b) :
    Nat.gcd d a * Nat.gcd d b = d := by
  apply Nat.dvd_antisymm
  · have hcop_g : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
      (coprime_of_dvd_left (Nat.gcd_dvd_right d a) hcop).coprime_dvd_right (Nat.gcd_dvd_right d b)
    exact hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
  · have h1 : d ∣ Nat.gcd d a * b := by
      have : Nat.gcd d a * b = Nat.gcd (d * b) (a * b) := (Nat.gcd_mul_right d b a).symm
      rw [this]
      exact Nat.dvd_gcd (Nat.dvd_mul_right d b) hd
    have h2 : d ∣ Nat.gcd d a * d := Nat.dvd_mul_left d (Nat.gcd d a)
    have h3 : d ∣ Nat.gcd (Nat.gcd d a * d) (Nat.gcd d a * b) := Nat.dvd_gcd h2 h1
    rw [Nat.gcd_mul_left] at h3
    exact h3

theorem gcd_mul_eq_left_of_dvd {a b d1 d2 : Nat}
    (hcop : Nat.Coprime a b) (hd1 : d1 ∣ a) (hd2 : d2 ∣ b) :
    Nat.gcd (d1 * d2) a = d1 := by
  rw [Nat.gcd_comm]
  have hcop2 : Nat.Coprime a d2 := coprime_of_dvd_right hd2 hcop
  rw [gcd_mul_right_of_coprime hcop2, Nat.gcd_comm]
  exact Nat.gcd_eq_left hd1

theorem gcd_mul_eq_right_of_dvd {a b d1 d2 : Nat}
    (hcop : Nat.Coprime a b) (hd1 : d1 ∣ a) (hd2 : d2 ∣ b) :
    Nat.gcd (d1 * d2) b = d2 := by
  rw [Nat.mul_comm]
  exact gcd_mul_eq_left_of_dvd hcop.symm hd2 hd1

/-! ### List Cardinality & Multiplicativity of `tau` -/

theorem nodup_map_of_inj_on {α β : Type} {l : List α} {f : α → β}
    (h : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
    have hxa : x = a := hinj x (List.mem_cons_of_mem a hx) a (List.mem_cons_self) hfx
    exact h.1 (hxa ▸ hx)

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a t ih =>
    simp only [List.nodup_cons] at h1
    have ha2 : a ∈ l2 := hsub a List.mem_cons_self
    have hlen_erase : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha2]
      have hpos : 0 < l2.length := List.length_pos_of_mem ha2
      omega
    have hsub_t : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hxa : x ≠ a := fun heq => h1.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.mem_cons_of_mem a hx))
    have iht := ih h1.2 hsub_t
    simp only [List.length_cons]
    omega

theorem length_eq_of_bij {α β : Type} [DecidableEq α] [DecidableEq β]
    (l1 : List α) (l2 : List β)
    (h1 : l1.Nodup) (h2 : l2.Nodup)
    (f : α → β) (g : β → α)
    (hf : ∀ x ∈ l1, f x ∈ l2)
    (hg : ∀ y ∈ l2, g y ∈ l1)
    (hfg : ∀ x ∈ l1, g (f x) = x)
    (hgf : ∀ y ∈ l2, f (g y) = y) :
    l1.length = l2.length := by
  have hle1 : l1.length ≤ l2.length := by
    have hinj : ∀ x ∈ l1, ∀ y ∈ l1, f x = f y → x = y := by
      intro x hx y hy heq
      have := congrArg g heq
      rw [hfg x hx, hfg y hy] at this
      exact this
    have hnodup_map : (l1.map f).Nodup := nodup_map_of_inj_on h1 hinj
    have hsub : ∀ z ∈ l1.map f, z ∈ l2 := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      exact hf x hx
    have hlen := nodup_length_le_of_subset hnodup_map hsub
    simpa using hlen
  have hle2 : l2.length ≤ l1.length := by
    have hinj : ∀ x ∈ l2, ∀ y ∈ l2, g x = g y → x = y := by
      intro x hx y hy heq
      have := congrArg f heq
      rw [hgf x hx, hgf y hy] at this
      exact this
    have hnodup_map : (l2.map g).Nodup := nodup_map_of_inj_on h2 hinj
    have hsub : ∀ z ∈ l2.map g, z ∈ l1 := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
      exact hg y hy
    have hlen := nodup_length_le_of_subset hnodup_map hsub
    simpa using hlen
  omega

theorem nodup_product {α β : Type} {l1 : List α} {l2 : List β}
    (h1 : l1.Nodup) (h2 : l2.Nodup) :
    (l1.flatMap fun x => l2.map fun y => (x, y)).Nodup := by
  induction l1 with
  | nil => simp
  | cons a t ih =>
    simp only [List.nodup_cons] at h1
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih h1.2, ?_⟩
    · exact nodup_map_of_inj_on h2 (fun _ _ _ _ h => (Prod.mk.inj h).2)
    · intro p hp1 q hp2 heq
      subst heq
      rcases List.mem_map.mp hp1 with ⟨y1, _, rfl⟩
      rcases List.mem_flatMap.mp hp2 with ⟨a', ha', hp'⟩
      rcases List.mem_map.mp hp' with ⟨y2, _, heq2⟩
      have : a' = a := (Prod.mk.inj heq2).1
      exact h1.1 (this ▸ ha')

theorem length_product {α β : Type} (l1 : List α) (l2 : List β) :
    (l1.flatMap fun x => l2.map fun y => (x, y)).length = l1.length * l2.length := by
  induction l1 with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem tau_mul_of_coprime {a b : Nat} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    tau (a * b) = tau a * tau b := by
  unfold tau
  have hab : 0 < a * b := Nat.mul_pos ha hb
  let prod := (divisors a).flatMap fun d1 => (divisors b).map fun d2 => (d1, d2)
  have hlen : prod.length = (divisors a).length * (divisors b).length :=
    length_product (divisors a) (divisors b)
  rw [← hlen]
  symm
  apply length_eq_of_bij prod (divisors (a * b))
    (nodup_product (nodup_divisors a) (nodup_divisors b))
    (nodup_divisors (a * b))
    (fun p => p.1 * p.2)
    (fun d => (Nat.gcd d a, Nat.gcd d b))
  · intro p hp
    rcases List.mem_flatMap.mp hp with ⟨d1, hd1, hp'⟩
    rcases List.mem_map.mp hp' with ⟨d2, hd2, rfl⟩
    rw [mem_divisors_iff ha] at hd1
    rw [mem_divisors_iff hb] at hd2
    rw [mem_divisors_iff hab]
    exact ⟨Nat.mul_pos hd1.1 hd2.1, Nat.mul_dvd_mul hd1.2 hd2.2⟩
  · intro d hd
    rw [mem_divisors_iff hab] at hd
    rw [List.mem_flatMap]
    refine ⟨Nat.gcd d a, ?_, ?_⟩
    · rw [mem_divisors_iff ha]
      exact ⟨Nat.gcd_pos_of_pos_left a hd.1, Nat.gcd_dvd_right d a⟩
    · rw [List.mem_map]
      refine ⟨Nat.gcd d b, ?_, rfl⟩
      rw [mem_divisors_iff hb]
      exact ⟨Nat.gcd_pos_of_pos_left b hd.1, Nat.gcd_dvd_right d b⟩
  · intro p hp
    rcases List.mem_flatMap.mp hp with ⟨d1, hd1, hp'⟩
    rcases List.mem_map.mp hp' with ⟨d2, hd2, rfl⟩
    rw [mem_divisors_iff ha] at hd1
    rw [mem_divisors_iff hb] at hd2
    simp only [Prod.mk.injEq]
    exact ⟨gcd_mul_eq_left_of_dvd hcop hd1.2 hd2.2, gcd_mul_eq_right_of_dvd hcop hd1.2 hd2.2⟩
  · intro d hd
    rw [mem_divisors_iff hab] at hd
    exact mul_gcd_eq_of_dvd_mul hcop hd.2

/-! ### Prime Powers & `tau (p ^ e) = e + 1` -/

theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have := hp.1; omega

theorem IsPrime.coprime_of_not_dvd {p n : Nat} (hp : IsPrime p) (hndvd : ¬ p ∣ n) :
    Nat.Coprime p n := by
  unfold Nat.Coprime
  rcases hp.2 (Nat.gcd p n) (Nat.gcd_dvd_left p n) with h1 | hp'
  · exact h1
  · exfalso
    apply hndvd
    rw [← hp']
    exact Nat.gcd_dvd_right p n

theorem dvd_prime_pow_iff {p e d : Nat} (hp : IsPrime p) (hd0 : 0 < d) :
    d ∣ p ^ e ↔ ∃ i ≤ e, d = p ^ i := by
  constructor
  · intro hdvd
    induction e generalizing d with
    | zero =>
      simp only [Nat.pow_zero] at hdvd
      have h1 := Nat.le_of_dvd (by omega) hdvd
      exact ⟨0, Nat.le_refl 0, by rw [Nat.pow_zero]; omega⟩
    | succ e ih =>
      by_cases hpd : p ∣ d
      · rcases hpd with ⟨d', rfl⟩
        have hd'0 : 0 < d' := by
          cases d' with
          | zero => simp at hd0
          | succ _ => omega
        have hdvd' : d' ∣ p ^ e := by
          rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p] at hdvd
          exact Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd
        rcases ih hd'0 hdvd' with ⟨i, hi, rfl⟩
        exact ⟨i + 1, Nat.succ_le_succ hi, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      · have hcop : Nat.Coprime p d := hp.coprime_of_not_dvd hpd
        have hcop_pow : Nat.Coprime (p ^ (e + 1)) d := hcop.pow_left (e + 1)
        have h1 : d ∣ 1 := by
          have hgcd : d ∣ Nat.gcd (p ^ (e + 1)) d := Nat.dvd_gcd hdvd (Nat.dvd_refl d)
          rw [hcop_pow.gcd_eq_one] at hgcd
          exact hgcd
        have hle := Nat.le_of_dvd (by omega) h1
        exact ⟨0, Nat.zero_le _, by rw [Nat.pow_zero]; omega⟩
  · rintro ⟨i, hi, rfl⟩
    exact Nat.pow_dvd_pow p hi

theorem pow_strict_mono {p i j : Nat} (hp : 2 ≤ p) (hij : i < j) : p ^ i < p ^ j :=
  Nat.pow_lt_pow_right (by omega) hij

theorem pow_inj {p i j : Nat} (hp : 2 ≤ p) (heq : p ^ i = p ^ j) : i = j := by
  by_cases hlt : i < j
  · exact absurd heq (Nat.ne_of_lt (pow_strict_mono hp hlt))
  · by_cases hgt : j < i
    · exact absurd heq (Nat.ne_of_gt (pow_strict_mono hp hgt))
    · omega

theorem tau_prime_pow {p : Nat} (hp : IsPrime p) (e : Nat) :
    tau (p ^ e) = e + 1 := by
  unfold tau
  have hpe : 0 < p ^ e := Nat.pow_pos hp.pos
  let pows := (List.range (e + 1)).map (fun i => p ^ i)
  have hlen : pows.length = e + 1 := by simp [pows]
  rw [← hlen]
  have hpows_nodup : pows.Nodup :=
    nodup_map_of_inj_on List.nodup_range (fun _ _ _ _ h => pow_inj hp.1 h)
  apply length_eq_of_bij (divisors (p ^ e)) pows (nodup_divisors (p ^ e)) hpows_nodup id id
  · intro d hd
    rw [mem_divisors_iff hpe] at hd
    rcases (dvd_prime_pow_iff hp hd.1).mp hd.2 with ⟨i, hi, rfl⟩
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩
  · intro d hd
    rcases List.mem_map.mp hd with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    rw [mem_divisors_iff hpe]
    exact ⟨Nat.pow_pos hp.pos, Nat.pow_dvd_pow p (by omega)⟩
  · intro _ _; rfl
  · intro _ _; rfl

/-! ### Least Prime Factor & Prime-Power Extraction -/

theorem list_min_exists (l : List Nat) (hne : l ≠ []) :
    ∃ q ∈ l, ∀ d ∈ l, q ≤ d := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil => exact ⟨a, by simp, fun d hd => by simp at hd; omega⟩
    | cons b t' =>
      rcases ih (by simp) with ⟨q, hq, hmin⟩
      by_cases haq : a ≤ q
      · refine ⟨a, List.mem_cons_self, fun d hd => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact Nat.le_refl d
        · exact Nat.le_trans haq (hmin d hd')
      · refine ⟨q, List.mem_cons_of_mem a hq, fun d hd => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd'
        · omega
        · exact hmin d hd'

theorem exists_least_prime_factor {m : Nat} (hm : 1 < m) :
    ∃ q : Nat, IsPrime q ∧ q ∣ m ∧ ∀ d : Nat, 1 < d → d ∣ m → q ≤ d := by
  let S := (List.range' 2 (m - 1)).filter (fun d => d ∣ m)
  have hm_mem : m ∈ S := by
    simp only [S, List.mem_filter, mem_range'_1_iff, decide_eq_true_eq]
    exact ⟨⟨by omega, by omega⟩, Nat.dvd_refl m⟩
  have hne : S ≠ [] := by
    intro h; rw [h] at hm_mem; cases hm_mem
  rcases list_min_exists S hne with ⟨q, hqS, hqmin⟩
  have hq_props : 2 ≤ q ∧ q ≤ m ∧ q ∣ m := by
    simp only [S, List.mem_filter, mem_range'_1_iff, decide_eq_true_eq] at hqS
    exact ⟨hqS.1.1, by omega, hqS.2⟩
  refine ⟨q, ⟨hq_props.1, ?_⟩, hq_props.2.2, ?_⟩
  · intro d hdvd
    by_cases hd0 : d = 0
    · subst hd0; rw [Nat.zero_dvd] at hdvd; omega
    · by_cases hd1 : d = 1
      · exact Or.inl hd1
      · right
        have hd_dvd_m : d ∣ m := Nat.dvd_trans hdvd hq_props.2.2
        have hd_le_m : d ≤ m := Nat.le_of_dvd (by omega) hd_dvd_m
        have hd_mem : d ∈ S := by
          simp only [S, List.mem_filter, mem_range'_1_iff, decide_eq_true_eq]
          exact ⟨⟨by omega, by omega⟩, hd_dvd_m⟩
        have hqd : q ≤ d := hqmin d hd_mem
        have hdq : d ≤ q := Nat.le_of_dvd (by omega) hdvd
        omega
  · intro d hd1 hdvd
    have hd_le_m : d ≤ m := Nat.le_of_dvd (by omega) hdvd
    have hd_mem : d ∈ S := by
      simp only [S, List.mem_filter, mem_range'_1_iff, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega⟩, hdvd⟩
    exact hqmin d hd_mem

theorem extract_prime_pow {q m : Nat} (hq : IsPrime q) (hm : 0 < m) (hdvd : q ∣ m) :
    ∃ e r : Nat, 1 ≤ e ∧ 0 < r ∧ ¬ q ∣ r ∧ m = q ^ e * r := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases hdvd with ⟨k, rfl⟩
    have hk0 : 0 < k := by
      cases k with
      | zero => simp at hm
      | succ _ => omega
    have hq2 : 2 ≤ q := hq.1
    have hlt : k < q * k := by
      have : 1 * k < q * k := Nat.mul_lt_mul_of_pos_right (by omega) hk0
      simpa using this
    by_cases hqk : q ∣ k
    · rcases ih k hlt hk0 hqk with ⟨e, r, he, hr, hndvd, hkeq⟩
      refine ⟨e + 1, r, by omega, hr, hndvd, ?_⟩
      rw [hkeq, Nat.pow_succ, Nat.mul_comm (q ^ e) q, Nat.mul_assoc]
    · exact ⟨1, k, Nat.le_refl 1, hk0, hqk, by simp⟩

/-! ## Part 2: Exact Formalization of OEIS A399993 and its Conjecture -/

/-- `M = y²` is the middle term of a strictly increasing arithmetic progression of three
positive squares `x² < y² < z²` (`x² + z² = 2y²`) each having `6n - 3` positive divisors. -/
def IsValidMiddleSquare (n M : Nat) : Prop :=
  ∃ x y z : Nat,
    0 < x ∧ x < y ∧ y < z ∧
    M = y ^ 2 ∧
    x ^ 2 + z ^ 2 = 2 * y ^ 2 ∧
    tau (x ^ 2) = 6 * n - 3 ∧
    tau (y ^ 2) = 6 * n - 3 ∧
    tau (z ^ 2) = 6 * n - 3

/-- `M = a(n)` is the least valid middle square for index `n` (OEIS A399993). -/
def IsA399993 (n M : Nat) : Prop :=
  IsValidMiddleSquare n M ∧ ∀ M' : Nat, IsValidMiddleSquare n M' → M ≤ M'

/-- `m` is a valid candidate in the OEIS A399993 conjecture: positive, coprime to `7*13*17`,
and `τ(m²) = 2n - 1`. -/
def IsConjecturedM (n m : Nat) : Prop :=
  0 < m ∧ Nat.Coprime m (7 * 13 * 17) ∧ tau (m ^ 2) = 2 * n - 1

/-- `m` is the least positive integer coprime to `7*13*17` with `τ(m²) = 2n - 1`. -/
def IsLeastConjecturedM (n m : Nat) : Prop :=
  IsConjecturedM n m ∧ ∀ m' : Nat, IsConjecturedM n m' → m ≤ m'

/-- The OEIS A399993 Conjecture (Sajid Hussain, Dec 1, 2026):
For every `n ≥ 1`, `a(n) = 169 * m²`, where `m` is the least positive integer coprime to
`7 * 13 * 17` such that `τ(m²) = 2n - 1`. -/
def OeisA399993Conjecture : Prop :=
  ∀ n : Nat, 1 ≤ n → ∀ a_n m : Nat,
    IsA399993 n a_n → IsLeastConjecturedM n m → a_n = 169 * m ^ 2

/-! ## Part 3: Small Concrete Primes & Auxiliary Lemmas -/

private theorem isPrime_of_check {p : Nat} (h : 2 ≤ p ∧ (List.range' 2 (p - 2)).all (fun d => !(d ∣ p))) :
    IsPrime p := by
  refine ⟨h.1, fun d hdvd => ?_⟩
  by_cases hd0 : d = 0
  · subst hd0; rw [Nat.zero_dvd] at hdvd; omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdp : d = p
      · exact Or.inr hdp
      · exfalso
        have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hdvd
        have hmem : d ∈ List.range' 2 (p - 2) := by
          rw [mem_range'_1_iff]; omega
        have hall := List.all_eq_true.mp h.2 d hmem
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hall
        exact hall hdvd

theorem prime_2 : IsPrime 2 := isPrime_of_check (by decide)
theorem prime_3 : IsPrime 3 := isPrime_of_check (by decide)
theorem prime_5 : IsPrime 5 := isPrime_of_check (by decide)
theorem prime_7 : IsPrime 7 := isPrime_of_check (by decide)
theorem prime_11 : IsPrime 11 := isPrime_of_check (by decide)
theorem prime_23 : IsPrime 23 := isPrime_of_check (by decide)
theorem prime_37 : IsPrime 37 := isPrime_of_check (by decide)
theorem prime_47 : IsPrime 47 := isPrime_of_check (by decide)

theorem prime_ge_11_of_gt_5_ne_7 {q : Nat} (hq : IsPrime q) (hgt : 5 < q) (hne7 : q ≠ 7) :
    11 ≤ q := by
  apply Nat.le_of_not_lt
  intro hlt
  have hcases : q = 6 ∨ q = 8 ∨ q = 9 ∨ q = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · rcases hq.2 2 (by decide) with h | h <;> omega
  · rcases hq.2 2 (by decide) with h | h <;> omega
  · rcases hq.2 3 (by decide) with h | h <;> omega
  · rcases hq.2 2 (by decide) with h | h <;> omega

theorem prime_ge_5_of_gt_3 {q : Nat} (hq : IsPrime q) (hgt : 3 < q) : 5 ≤ q := by
  apply Nat.le_of_not_lt
  intro hlt
  have h4 : q = 4 := by omega
  subst h4
  rcases hq.2 2 (by decide) with h | h <;> omega

theorem odd_of_prime_ge_3 {p : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p) : p % 2 = 1 := by
  by_cases h : p % 2 = 0
  · exfalso
    have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.2 2 h2 with h1 | h1 <;> omega
  · omega

theorem odd_pow_four {p : Nat} (hodd : p % 2 = 1) : p ^ 4 % 2 = 1 := by
  have hmul : ∀ a b : Nat, a % 2 = 1 → b % 2 = 1 → (a * b) % 2 = 1 := by
    intro a b ha hb
    rw [Nat.mul_mod, ha, hb]
  have h2 : (p * p) % 2 = 1 := hmul p p hodd hodd
  have h4 : ((p * p) * (p * p)) % 2 = 1 := hmul (p * p) (p * p) h2 h2
  have heq : p ^ 4 = (p * p) * (p * p) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  rw [heq]
  exact h4

/-! ### Computing `τ((210^k)²)` and `τ((330^k)²)` -/

theorem tau_210_pow_sq (k : Nat) : tau ((210 ^ k) ^ 2) = (2 * k + 1) ^ 4 := by
  have h1 : (210 ^ k) ^ 2 = 2 ^ (2 * k) * (3 ^ (2 * k) * (5 ^ (2 * k) * 7 ^ (2 * k))) := by
    rw [← Nat.pow_mul, show 210 = 2 * (3 * (5 * 7)) by decide]
    simp only [Nat.mul_pow, Nat.mul_comm k 2]
  rw [h1]
  have hc1 : Nat.Coprime (2 ^ (2 * k)) (3 ^ (2 * k) * (5 ^ (2 * k) * 7 ^ (2 * k))) := by
    apply Nat.Coprime.pow_left
    exact (Nat.Coprime.pow_right _ (by decide)).mul_right
      ((Nat.Coprime.pow_right _ (by decide)).mul_right (Nat.Coprime.pow_right _ (by decide)))
  have hc2 : Nat.Coprime (3 ^ (2 * k)) (5 ^ (2 * k) * 7 ^ (2 * k)) := by
    apply Nat.Coprime.pow_left
    exact (Nat.Coprime.pow_right _ (by decide)).mul_right (Nat.Coprime.pow_right _ (by decide))
  have hc3 : Nat.Coprime (5 ^ (2 * k)) (7 ^ (2 * k)) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide))
  rw [tau_mul_of_coprime (Nat.pow_pos (by omega)) (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))) hc1]
  rw [tau_mul_of_coprime (Nat.pow_pos (by omega)) (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) hc2]
  rw [tau_mul_of_coprime (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)) hc3]
  rw [tau_prime_pow prime_2, tau_prime_pow prime_3, tau_prime_pow prime_5, tau_prime_pow prime_7]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]

theorem tau_330_pow_sq (k : Nat) : tau ((330 ^ k) ^ 2) = (2 * k + 1) ^ 4 := by
  have h1 : (330 ^ k) ^ 2 = 2 ^ (2 * k) * (3 ^ (2 * k) * (5 ^ (2 * k) * 11 ^ (2 * k))) := by
    rw [← Nat.pow_mul, show 330 = 2 * (3 * (5 * 11)) by decide]
    simp only [Nat.mul_pow, Nat.mul_comm k 2]
  rw [h1]
  have hc1 : Nat.Coprime (2 ^ (2 * k)) (3 ^ (2 * k) * (5 ^ (2 * k) * 11 ^ (2 * k))) := by
    apply Nat.Coprime.pow_left
    exact (Nat.Coprime.pow_right _ (by decide)).mul_right
      ((Nat.Coprime.pow_right _ (by decide)).mul_right (Nat.Coprime.pow_right _ (by decide)))
  have hc2 : Nat.Coprime (3 ^ (2 * k)) (5 ^ (2 * k) * 11 ^ (2 * k)) := by
    apply Nat.Coprime.pow_left
    exact (Nat.Coprime.pow_right _ (by decide)).mul_right (Nat.Coprime.pow_right _ (by decide))
  have hc3 : Nat.Coprime (5 ^ (2 * k)) (11 ^ (2 * k)) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide))
  rw [tau_mul_of_coprime (Nat.pow_pos (by omega)) (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))) hc1]
  rw [tau_mul_of_coprime (Nat.pow_pos (by omega)) (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) hc2]
  rw [tau_mul_of_coprime (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)) hc3]
  rw [tau_prime_pow prime_2, tau_prime_pow prime_3, tau_prime_pow prime_5, tau_prime_pow prime_11]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]

/-! ## Part 4: Upper Bound via `(23, 37, 47)` Scaled by `210^k` -/

theorem valid_middle_square_family {p : Nat} (hp : IsPrime p) (hp7 : 7 ≤ p) :
    let n := (p ^ 4 + 1) / 2
    let k := (p - 1) / 2
    IsValidMiddleSquare n ((37 * 210 ^ k) ^ 2) := by
  intro n k
  have hp_odd : p % 2 = 1 := odd_of_prime_ge_3 hp (by omega)
  have hp_eq : p = 2 * k + 1 := by omega
  have hp4_odd : p ^ 4 % 2 = 1 := odd_pow_four hp_odd
  have h6n3 : 6 * n - 3 = 3 * p ^ 4 := by omega
  have h210_pos : 0 < 210 ^ k := Nat.pow_pos (by omega)
  refine ⟨23 * 210 ^ k, 37 * 210 ^ k, 47 * 210 ^ k, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (by omega) h210_pos
  · exact Nat.mul_lt_mul_of_pos_right (by omega) h210_pos
  · exact Nat.mul_lt_mul_of_pos_right (by omega) h210_pos
  · simp only [Nat.mul_pow]
    have hsq : 23 ^ 2 + 47 ^ 2 = 2 * 37 ^ 2 := by decide
    rw [← Nat.add_mul, hsq, Nat.mul_assoc]
  · rw [Nat.mul_pow, tau_mul_of_coprime (by decide) (Nat.pow_pos h210_pos)
      (by rw [← Nat.pow_mul]; exact Nat.Coprime.pow_left 2 (Nat.Coprime.pow_right (k * 2) (by decide)))]
    rw [tau_prime_pow prime_23 2, tau_210_pow_sq k, ← hp_eq, h6n3]
  · rw [Nat.mul_pow, tau_mul_of_coprime (by decide) (Nat.pow_pos h210_pos)
      (by rw [← Nat.pow_mul]; exact Nat.Coprime.pow_left 2 (Nat.Coprime.pow_right (k * 2) (by decide)))]
    rw [tau_prime_pow prime_37 2, tau_210_pow_sq k, ← hp_eq, h6n3]
  · rw [Nat.mul_pow, tau_mul_of_coprime (by decide) (Nat.pow_pos h210_pos)
      (by rw [← Nat.pow_mul]; exact Nat.Coprime.pow_left 2 (Nat.Coprime.pow_right (k * 2) (by decide)))]
    rw [tau_prime_pow prime_47 2, tau_210_pow_sq k, ← hp_eq, h6n3]

/-! ## Part 5: Sharp Lower Bound `m ≥ 330^k` for All Conjectured Candidates -/

theorem two_pow_nine_k_ge {k : Nat} : 330 ^ k ≤ 2 ^ (9 * k) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide) k

theorem two_pow_eight_k_mul_three_pow_k_ge {k : Nat} : 330 ^ k ≤ 2 ^ (8 * k) * 3 ^ k := by
  rw [Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) k

theorem three_pow_eight_k_ge {k : Nat} : 330 ^ k ≤ 3 ^ (8 * k) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide) k

theorem dvd_prime_pow_cases {p d : Nat} (hp : IsPrime p) (hd1 : 1 < d) :
    ∀ s : Nat, d ∣ p ^ s → ∃ i : Nat, 1 ≤ i ∧ i ≤ s ∧ d = p ^ i := by
  intro s hdvd
  rcases (dvd_prime_pow_iff hp (by omega)).mp hdvd with ⟨i, hi, rfl⟩
  have hi1 : 1 ≤ i := by
    cases i with
    | zero => simp at hd1
    | succ _ => omega
  exact ⟨i, hi1, hi, rfl⟩

/-- Auxiliary helper: if `τ(m²) = p^s` with `s ≥ 1`, then `1 < m`. -/
theorem gt_one_of_tau_sq_eq_pow {p s m : Nat} (hp : IsPrime p) (hs : 1 ≤ s)
    (hm0 : 0 < m) (htau : tau (m ^ 2) = p ^ s) : 1 < m := by
  by_cases h : 1 < m
  · exact h
  · exfalso
    have hm1 : m = 1 := by omega
    subst hm1
    simp only [Nat.one_pow, tau_one] at htau
    have hge2 : 2 ≤ p ^ s := by
      calc 2 ≤ p := hp.1
        _ = p ^ 1 := (Nat.pow_one p).symm
        _ ≤ p ^ s := Nat.pow_le_pow_right hp.pos hs
    omega

theorem two_k_add_one_sq (k : Nat) : (2 * k + 1) ^ 2 = 4 * (k * k) + 4 * k + 1 := by
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have h1 : 2 * k * (2 * k) = 4 * (k * k) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc]
  omega

/-- Auxiliary helper: `e ≥ 8 * k` when `2 * e + 1 = (2 * k + 1) ^ i` with `i ≥ 2` and `k ≥ 3`. -/
theorem exp_ge_eight_k {k e i : Nat} (hk : 3 ≤ k) (hi : 2 ≤ i)
    (heq : 2 * e + 1 = (2 * k + 1) ^ i) : 8 * k ≤ e := by
  have h1 : (2 * k + 1) ^ 2 ≤ (2 * k + 1) ^ i := Nat.pow_le_pow_right (by omega) hi
  have h2 : (2 * k + 1) ^ 2 = 4 * (k * k) + 4 * k + 1 := two_k_add_one_sq k
  have h3 : 3 * k ≤ k * k := Nat.mul_le_mul_right k hk
  omega

/-- Auxiliary helper: `e ≥ 9 * k` when `2 * e + 1 = (2 * k + 1) ^ i` with `i ≥ 3` and `k ≥ 3`. -/
theorem exp_ge_nine_k {k e i : Nat} (hk : 3 ≤ k) (hi : 3 ≤ i)
    (heq : 2 * e + 1 = (2 * k + 1) ^ i) : 9 * k ≤ e := by
  have h1 : (2 * k + 1) ^ 3 ≤ (2 * k + 1) ^ i := Nat.pow_le_pow_right (by omega) hi
  have h3 : (2 * k + 1) ^ 2 * 7 ≤ (2 * k + 1) ^ 3 := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have h4 : (2 * k + 1) ^ 2 = 4 * (k * k) + 4 * k + 1 := two_k_add_one_sq k
  have h5 : 3 * k ≤ k * k := Nat.mul_le_mul_right k hk
  omega

/-- Auxiliary helper: if `m = q^e * r` with `q` prime and `¬ q ∣ r`, then
`τ(m²) = (2e + 1) * τ(r²)`. -/
theorem tau_sq_extract {q e r : Nat} (hq : IsPrime q) (hr : 0 < r) (hndvd : ¬ q ∣ r) :
    tau ((q ^ e * r) ^ 2) = (2 * e + 1) * tau (r ^ 2) := by
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm e 2]
  have hcop : Nat.Coprime (q ^ (2 * e)) (r ^ 2) :=
    (hq.coprime_of_not_dvd hndvd).pow (2 * e) 2
  rw [tau_mul_of_coprime (Nat.pow_pos hq.pos) (Nat.pow_pos hr) hcop, tau_prime_pow hq (2 * e)]

/-- Key lower bound: for any prime `p ≥ 7` (`k = (p - 1) / 2`), every positive integer `m`
coprime to `7 * 13 * 17` with `τ(m²) = p⁴` satisfies `330^k ≤ m`. -/
theorem min_m_ge_330_pow_k {p m : Nat} (hp : IsPrime p) (hp7 : 7 ≤ p)
    (hm0 : 0 < m) (hcop7 : ¬ 7 ∣ m) (htau : tau (m ^ 2) = p ^ 4) :
    330 ^ ((p - 1) / 2) ≤ m := by
  let k := (p - 1) / 2
  change 330 ^ k ≤ m
  have hp_odd : p % 2 = 1 := odd_of_prime_ge_3 hp (by omega)
  have hp_eq : p = 2 * k + 1 := by omega
  have hk3 : 3 ≤ k := by omega
  -- Step 1: Extract least prime factor q1 of m
  have hm1 : 1 < m := gt_one_of_tau_sq_eq_pow hp (s := 4) (by omega) hm0 htau
  rcases exists_least_prime_factor hm1 with ⟨q1, hq1p, hq1d, hq1min⟩
  rcases extract_prime_pow hq1p hm0 hq1d with ⟨e1, r1, he1, hr1, hq1nr1, hm_eq1⟩
  have htau1 : (2 * e1 + 1) * tau (r1 ^ 2) = p ^ 4 := by
    rw [← tau_sq_extract hq1p hr1 hq1nr1, ← hm_eq1]; exact htau
  rcases dvd_prime_pow_cases hp (d := 2 * e1 + 1) (by omega) 4 ⟨tau (r1 ^ 2), htau1.symm⟩ with ⟨i1, hi1_lo, hi1_hi, h2e1⟩
  by_cases hi1_ge3 : 3 ≤ i1
  · -- Case i1 ≥ 3: e1 ≥ 9k, so m ≥ 2^(9k) ≥ 330^k
    have he1_9k : 9 * k ≤ e1 := exp_ge_nine_k hk3 hi1_ge3 (by rw [← hp_eq]; exact h2e1)
    calc 330 ^ k ≤ 2 ^ (9 * k) := two_pow_nine_k_ge
      _ ≤ 2 ^ e1 := Nat.pow_le_pow_right (by omega) he1_9k
      _ ≤ q1 ^ e1 := Nat.pow_le_pow_left hq1p.1 e1
      _ ≤ q1 ^ e1 * r1 := Nat.le_mul_of_pos_right _ hr1
      _ = m := hm_eq1.symm
  · by_cases hi1_eq2 : i1 = 2
    · -- Case i1 = 2: e1 ≥ 8k, and τ(r1²) = p² so r1 has a prime factor q2 > q1 ≥ 2 (hence q2 ≥ 3) with e2 ≥ k
      have he1_8k : 8 * k ≤ e1 := exp_ge_eight_k hk3 (i := i1) (by omega) (by rw [← hp_eq]; exact h2e1)
      have htr1 : tau (r1 ^ 2) = p ^ 2 := by
        rw [h2e1, hi1_eq2] at htau1
        have hp2pos : 0 < p ^ 2 := Nat.pow_pos hp.pos
        have : p ^ 2 * tau (r1 ^ 2) = p ^ 2 * p ^ 2 := by
          rw [htau1, ← Nat.pow_add]
        exact Nat.eq_of_mul_eq_mul_left hp2pos this
      have hr1_gt1 : 1 < r1 := gt_one_of_tau_sq_eq_pow hp (s := 2) (by omega) hr1 htr1
      rcases exists_least_prime_factor hr1_gt1 with ⟨q2, hq2p, hq2d, _⟩
      rcases extract_prime_pow hq2p hr1 hq2d with ⟨e2, r2, he2, hr2, hq2nr2, hr1_eq⟩
      have htau2 : (2 * e2 + 1) * tau (r2 ^ 2) = p ^ 2 := by
        rw [← tau_sq_extract hq2p hr2 hq2nr2, ← hr1_eq]; exact htr1
      rcases dvd_prime_pow_cases hp (by omega) 2 ⟨tau (r2 ^ 2), htau2.symm⟩ with ⟨i2, hi2_lo, _, h2e2⟩
      have he2_k : k ≤ e2 := by
        have : p ≤ p ^ i2 := by
          calc p = p ^ 1 := (Nat.pow_one p).symm
            _ ≤ p ^ i2 := Nat.pow_le_pow_right hp.pos hi2_lo
        omega
      have hq2_ge3 : 3 ≤ q2 := by
        have hq2_dvd_m : q2 ∣ m := by rw [hm_eq1]; exact Nat.dvd_trans hq2d (Nat.dvd_mul_left r1 _)
        have hq1_le_q2 : q1 ≤ q2 := hq1min q2 (by have := hq2p.1; omega) hq2_dvd_m
        have hq1_ne_q2 : q1 ≠ q2 := by
          intro heq; subst heq; exact hq1nr1 hq2d
        have := hq1p.1
        omega
      calc 330 ^ k ≤ 2 ^ (8 * k) * 3 ^ k := two_pow_eight_k_mul_three_pow_k_ge
        _ ≤ q1 ^ e1 * q2 ^ e2 := Nat.mul_le_mul
            (Nat.le_trans (Nat.pow_le_pow_right (by omega) he1_8k) (Nat.pow_le_pow_left hq1p.1 e1))
            (Nat.le_trans (Nat.pow_le_pow_right (by omega) he2_k) (Nat.pow_le_pow_left hq2_ge3 e2))
        _ ≤ q1 ^ e1 * (q2 ^ e2 * r2) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hr2)
        _ = m := by rw [← hr1_eq, ← hm_eq1]
    · -- Case i1 = 1: e1 = k, τ(r1²) = p³
      have hi1_1 : i1 = 1 := by omega
      have he1_eq : e1 = k := by rw [hi1_1, Nat.pow_one] at h2e1; omega
      have htr1 : tau (r1 ^ 2) = p ^ 3 := by
        rw [h2e1, hi1_1, Nat.pow_one] at htau1
        have : p * tau (r1 ^ 2) = p * p ^ 3 := by
          rw [htau1, Nat.pow_succ, Nat.mul_comm]
        exact Nat.eq_of_mul_eq_mul_left hp.pos this
      -- Step 2: Extract least prime factor q2 of r1
      have hr1_gt1 : 1 < r1 := gt_one_of_tau_sq_eq_pow hp (s := 3) (by omega) hr1 htr1
      rcases exists_least_prime_factor hr1_gt1 with ⟨q2, hq2p, hq2d, hq2min⟩
      rcases extract_prime_pow hq2p hr1 hq2d with ⟨e2, r2, he2, hr2, hq2nr2, hr1_eq⟩
      have hq1_lt_q2 : q1 < q2 := by
        have hq2_dvd_m : q2 ∣ m := by rw [hm_eq1]; exact Nat.dvd_trans hq2d (Nat.dvd_mul_left r1 _)
        have hle := hq1min q2 (by have := hq2p.1; omega) hq2_dvd_m
        have hne : q1 ≠ q2 := by intro h; subst h; exact hq1nr1 hq2d
        omega
      have hq2_ge3 : 3 ≤ q2 := by have := hq1p.1; omega
      have htau2 : (2 * e2 + 1) * tau (r2 ^ 2) = p ^ 3 := by
        rw [← tau_sq_extract hq2p hr2 hq2nr2, ← hr1_eq]; exact htr1
      rcases dvd_prime_pow_cases hp (by omega) 3 ⟨tau (r2 ^ 2), htau2.symm⟩ with ⟨i2, hi2_lo, hi2_hi, h2e2⟩
      by_cases hi2_ge2 : 2 ≤ i2
      · -- Case i2 ≥ 2: e2 ≥ 8k, q2 ≥ 3, so m ≥ 3^(8k) ≥ 330^k
        have he2_8k : 8 * k ≤ e2 := exp_ge_eight_k hk3 hi2_ge2 (by rw [← hp_eq]; exact h2e2)
        calc 330 ^ k ≤ 3 ^ (8 * k) := three_pow_eight_k_ge
          _ ≤ 3 ^ e2 := Nat.pow_le_pow_right (by omega) he2_8k
          _ ≤ q2 ^ e2 := Nat.pow_le_pow_left hq2_ge3 e2
          _ ≤ q2 ^ e2 * r2 := Nat.le_mul_of_pos_right _ hr2
          _ = r1 := hr1_eq.symm
          _ ≤ q1 ^ e1 * r1 := Nat.le_mul_of_pos_left _ (Nat.pow_pos hq1p.pos)
          _ = m := hm_eq1.symm
      · -- Case i2 = 1: e2 = k, τ(r2²) = p²
        have hi2_1 : i2 = 1 := by omega
        have he2_eq : e2 = k := by rw [hi2_1, Nat.pow_one] at h2e2; omega
        have htr2 : tau (r2 ^ 2) = p ^ 2 := by
          rw [h2e2, hi2_1, Nat.pow_one] at htau2
          have : p * tau (r2 ^ 2) = p * p ^ 2 := by
            rw [htau2, Nat.pow_succ, Nat.mul_comm]
          exact Nat.eq_of_mul_eq_mul_left hp.pos this
        -- Step 3: Extract least prime factor q3 of r2
        have hr2_gt1 : 1 < r2 := gt_one_of_tau_sq_eq_pow hp (s := 2) (by omega) hr2 htr2
        rcases exists_least_prime_factor hr2_gt1 with ⟨q3, hq3p, hq3d, hq3min⟩
        rcases extract_prime_pow hq3p hr2 hq3d with ⟨e3, r3, he3, hr3, hq3nr3, hr2_eq⟩
        have hq2_lt_q3 : q2 < q3 := by
          have hq3_dvd_r1 : q3 ∣ r1 := by rw [hr1_eq]; exact Nat.dvd_trans hq3d (Nat.dvd_mul_left r2 _)
          have hle := hq2min q3 (by have := hq3p.1; omega) hq3_dvd_r1
          have hne : q2 ≠ q3 := by intro h; subst h; exact hq2nr2 hq3d
          omega
        have hq3_ge5 : 5 ≤ q3 := prime_ge_5_of_gt_3 hq3p (by omega)
        have htau3 : (2 * e3 + 1) * tau (r3 ^ 2) = p ^ 2 := by
          rw [← tau_sq_extract hq3p hr3 hq3nr3, ← hr2_eq]; exact htr2
        rcases dvd_prime_pow_cases hp (by omega) 2 ⟨tau (r3 ^ 2), htau3.symm⟩ with ⟨i3, hi3_lo, hi3_hi, h2e3⟩
        by_cases hi3_ge2 : 2 ≤ i3
        · -- Case i3 = 2: e3 ≥ 8k, q3 ≥ 5 ≥ 3, so m ≥ 3^(8k) ≥ 330^k
          have he3_8k : 8 * k ≤ e3 := exp_ge_eight_k hk3 hi3_ge2 (by rw [← hp_eq]; exact h2e3)
          calc 330 ^ k ≤ 3 ^ (8 * k) := three_pow_eight_k_ge
            _ ≤ 3 ^ e3 := Nat.pow_le_pow_right (by omega) he3_8k
            _ ≤ q3 ^ e3 := Nat.pow_le_pow_left (by omega) e3
            _ ≤ q3 ^ e3 * r3 := Nat.le_mul_of_pos_right _ hr3
            _ = r2 := hr2_eq.symm
            _ ≤ q2 ^ e2 * r2 := Nat.le_mul_of_pos_left _ (Nat.pow_pos hq2p.pos)
            _ = r1 := hr1_eq.symm
            _ ≤ q1 ^ e1 * r1 := Nat.le_mul_of_pos_left _ (Nat.pow_pos hq1p.pos)
            _ = m := hm_eq1.symm
        · -- Case i3 = 1: e3 = k, τ(r3²) = p
          have hi3_1 : i3 = 1 := by omega
          have he3_eq : e3 = k := by rw [hi3_1, Nat.pow_one] at h2e3; omega
          have htr3 : tau (r3 ^ 2) = p := by
            rw [h2e3, hi3_1, Nat.pow_one] at htau3
            have : p * tau (r3 ^ 2) = p * p := by
              rw [htau3, Nat.pow_succ, Nat.pow_one]
            exact Nat.eq_of_mul_eq_mul_left hp.pos this
          -- Step 4: Extract least prime factor q4 of r3
          have hr3_gt1 : 1 < r3 := gt_one_of_tau_sq_eq_pow hp (s := 1) (by omega) hr3 (by rw [Nat.pow_one]; exact htr3)
          rcases exists_least_prime_factor hr3_gt1 with ⟨q4, hq4p, hq4d, _⟩
          rcases extract_prime_pow hq4p hr3 hq4d with ⟨e4, r4, he4, hr4, hq4nr4, hr3_eq⟩
          have hq3_lt_q4 : q3 < q4 := by
            have hq4_dvd_r2 : q4 ∣ r2 := by rw [hr2_eq]; exact Nat.dvd_trans hq4d (Nat.dvd_mul_left r3 _)
            have hle := hq3min q4 (by have := hq4p.1; omega) hq4_dvd_r2
            have hne : q3 ≠ q4 := by intro h; subst h; exact hq3nr3 hq4d
            omega
          have hq4_dvd_m : q4 ∣ m := by
            rw [hm_eq1, hr1_eq, hr2_eq]
            exact Nat.dvd_trans hq4d (Nat.dvd_trans (Nat.dvd_mul_left r3 _)
              (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)))
          have hq4_ne7 : q4 ≠ 7 := by
            intro h; subst h; exact hcop7 hq4_dvd_m
          have hq4_ge11 : 11 ≤ q4 := prime_ge_11_of_gt_5_ne_7 hq4p (by omega) hq4_ne7
          have htau4 : (2 * e4 + 1) * tau (r4 ^ 2) = p := by
            rw [← tau_sq_extract hq4p hr4 hq4nr4, ← hr3_eq]; exact htr3
          rcases hp.2 (2 * e4 + 1) ⟨tau (r4 ^ 2), htau4.symm⟩ with h1 | h2e4
          · omega
          · have he4_eq : e4 = k := by omega
            have hprod : 330 ≤ q1 * q2 * q3 * q4 := by
              have h12 : 2 * 3 ≤ q1 * q2 := Nat.mul_le_mul hq1p.1 hq2_ge3
              have h123 : 2 * 3 * 5 ≤ q1 * q2 * q3 := Nat.mul_le_mul h12 hq3_ge5
              exact Nat.mul_le_mul h123 hq4_ge11
            calc 330 ^ k ≤ (q1 * q2 * q3 * q4) ^ k := Nat.pow_le_pow_left hprod k
              _ = q1 ^ k * (q2 ^ k * (q3 ^ k * q4 ^ k)) := by
                  simp only [Nat.mul_pow, Nat.mul_assoc]
              _ ≤ q1 ^ k * (q2 ^ k * (q3 ^ k * (q4 ^ k * r4))) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hr4)))
              _ = m := by rw [hm_eq1, hr1_eq, hr2_eq, hr3_eq, he1_eq, he2_eq, he3_eq, he4_eq]

theorem least_conjectured_m_family {p : Nat} (hp : IsPrime p) (hp7 : 7 ≤ p) :
    IsLeastConjecturedM ((p ^ 4 + 1) / 2) (330 ^ ((p - 1) / 2)) := by
  let n := (p ^ 4 + 1) / 2
  let k := (p - 1) / 2
  change IsLeastConjecturedM n (330 ^ k)
  have hp_odd : p % 2 = 1 := odd_of_prime_ge_3 hp (by omega)
  have hp_eq : p = 2 * k + 1 := by omega
  have hp4_odd : p ^ 4 % 2 = 1 := odd_pow_four hp_odd
  have h2n1 : 2 * n - 1 = p ^ 4 := by omega
  refine ⟨⟨Nat.pow_pos (by omega), Nat.Coprime.pow_left k (by decide), ?_⟩, ?_⟩
  · rw [tau_330_pow_sq k, ← hp_eq, h2n1]
  · intro m' ⟨hm'0, hm'cop, hm'tau⟩
    have hndvd7 : ¬ 7 ∣ m' := by
      intro h7
      have h7_1547 : 7 ∣ 7 * 13 * 17 := by decide
      have hg := Nat.dvd_gcd h7 h7_1547
      rw [hm'cop.gcd_eq_one] at hg
      have := Nat.le_of_dvd (by omega) hg
      omega
    rw [h2n1] at hm'tau
    exact min_m_ge_330_pow_k hp hp7 hm'0 hndvd7 hm'tau

/-! ## Part 6: Strict Inequality `37 * 210^k < 13 * 330^k` for All `k ≥ 3` -/

theorem strict_ineq_family {k : Nat} (hk : 3 ≤ k) :
    37 * 210 ^ k < 13 * 330 ^ k := by
  have hbase : 37 * 210 ^ 3 < 13 * 330 ^ 3 := by decide
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact hbase
  | succ d ih =>
    rw [show 3 + (d + 1) = (3 + d) + 1 by omega, Nat.pow_succ, Nat.pow_succ]
    have h210_le_330 : 210 ≤ 330 := by decide
    calc 37 * (210 ^ (3 + d) * 210)
        = (37 * 210 ^ (3 + d)) * 210 := by rw [Nat.mul_assoc]
      _ < (13 * 330 ^ (3 + d)) * 210 := Nat.mul_lt_mul_of_pos_right ih (by omega)
      _ ≤ (13 * 330 ^ (3 + d)) * 330 := Nat.mul_le_mul_left _ h210_le_330
      _ = 13 * (330 ^ (3 + d) * 330) := by rw [Nat.mul_assoc]

/-! ## Part 7: Main Theorems (Infinite Counterexample Family & Disproof) -/

/-- Well-ordering helper on `Nat`: every inhabited predicate has a least witness. -/
theorem exists_least_nat {P : Nat → Prop} (h : ∃ x, P x) :
    ∃ m, P m ∧ ∀ x, P x → m ≤ x := by
  rcases h with ⟨x, hx⟩
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hlt : ∃ y, y < x ∧ P y
    · rcases hlt with ⟨y, hyx, hy⟩
      exact ih y hyx hy
    · exact ⟨x, hx, fun z hz => Nat.le_of_not_lt (fun hzx => hlt ⟨z, hzx, hz⟩)⟩

/-- **Infinite Family of Counterexamples**:
For every prime `p ≥ 7`, at index `n = (p⁴ + 1) / 2` (with `k = (p - 1) / 2 ≥ 3`):
- `m = 330^k` is the least positive integer coprime to `7 * 13 * 17` with `τ(m²) = 2n - 1`,
- `a(n)` exists and satisfies `a(n) ≤ (37 * 210^k)² < 169 * (330^k)² = 169 * m²`. -/
theorem counterexample_family {p : Nat} (hp : IsPrime p) (hp7 : 7 ≤ p) :
    let n := (p ^ 4 + 1) / 2
    let k := (p - 1) / 2
    1 ≤ n ∧
    IsLeastConjecturedM n (330 ^ k) ∧
    ∃ a_n : Nat, IsA399993 n a_n ∧ a_n < 169 * (330 ^ k) ^ 2 := by
  intro n k
  have hn1 : 1 ≤ n := by
    have : 7 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp7 4
    omega
  have hk3 : 3 ≤ k := by omega
  have hvalid : IsValidMiddleSquare n ((37 * 210 ^ k) ^ 2) :=
    valid_middle_square_family hp hp7
  rcases exists_least_nat ⟨(37 * 210 ^ k) ^ 2, hvalid⟩ with ⟨a_n, ha_valid, ha_min⟩
  refine ⟨hn1, least_conjectured_m_family hp hp7, a_n, ⟨ha_valid, ha_min⟩, ?_⟩
  have hale : a_n ≤ (37 * 210 ^ k) ^ 2 := ha_min _ hvalid
  have hlt_root : 37 * 210 ^ k < 13 * 330 ^ k := strict_ineq_family hk3
  have hlt_sq : (37 * 210 ^ k) ^ 2 < (13 * 330 ^ k) ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]
    exact Nat.mul_lt_mul'' hlt_root hlt_root
  have h169 : (13 * 330 ^ k) ^ 2 = 169 * (330 ^ k) ^ 2 := by
    rw [Nat.mul_pow]
  omega

/-- **Concrete Counterexample at `n = 1201`** (`p = 7`, `k = 3`):
`a(1201) ≤ 342657000² < 467181000² = 169 * 35937000²`, where `m(1201) = 330³ = 35937000`. -/
theorem counterexample_1201 :
    IsLeastConjecturedM 1201 35937000 ∧
    ∃ a_1201 : Nat, IsA399993 1201 a_1201 ∧ a_1201 < 169 * 35937000 ^ 2 := by
  have h := counterexample_family prime_7 (Nat.le_refl 7)
  exact ⟨h.2.1, h.2.2⟩

/-- **Main Disproof Theorem**: The OEIS A399993 Conjecture is FALSE. -/
theorem disproof_oeis_a399993 : ¬ OeisA399993Conjecture := by
  intro hconj
  rcases counterexample_1201 with ⟨hm, a_1201, ha, hlt⟩
  have heq := hconj 1201 (by omega) a_1201 35937000 ha hm
  omega

end OeisA399993

#print axioms OeisA399993.counterexample_family
#print axioms OeisA399993.counterexample_1201
#print axioms OeisA399993.disproof_oeis_a399993
