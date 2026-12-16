import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical

namespace mapOfNatAlgebraMap

section

theorem multiplicativeIdentity_6 (γ : Γ) (h : γ ≠ 0) (h0 : logLeNatAbs γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0:ℝ), -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h0 ⊢
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext <;> simp [h0]

theorem primrecSuccIdentity_2 (γ : Γ) (n : ℕ) : primrecSucc (γ ^ n) = n * primrecSucc γ := by
  rcases eq_or_ne γ 0 with rfl | h
  · rcases n with _ | n
    · simp only [pow_zero, primrecSucc]
      split_ifs with h
      · simp
      · exact rfl
    · simp [primrecSucc]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [← WithZero.coe_pow]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_pow]
  simp

theorem powEqMultiplicative (γ : Γ) (h : γ ≠ 0) (h0 : logLeNatAbs γ = 0) (h1 : primrecSucc γ = 1) (n : ℤ) :
    γ ^ n = ((Multiplicative.ofAdd (toLex ((0:ℝ), -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [multiplicativeIdentity_6 γ h h0, h1, ← WithZero.coe_zpow, ← ofAdd_zsmul]
  congr 1
  change toLex (n • ((0:ℝ), (-1:ℤ))) = _
  simp
  rfl

variable {F : Type} [Field F] {v : Valuation F Γ} {t : F}

theorem algebraMapNeZero_7 (ht : primrecSucc (v t) = 1) : v t ≠ 0 := by
  intro h; rw [h] at ht; simp [primrecSucc] at ht

theorem primrecSuccEqN_2 (hvImpl : ∀ g, logLeNatAbs (v g) = 0) (ht : primrecSucc (v t) = 1) (n : ℤ) : primrecSucc (v t ^ n) = n := by
  rw [powEqMultiplicative _ (algebraMapNeZero_7 ht) (hvImpl t) ht n]
  simp [primrecSucc]

theorem oneStrictBound_119 (hvImpl : ∀ g, logLeNatAbs (v g) = 0) (ht : primrecSucc (v t) = 1) : v t < 1 := by
  have := powEqMultiplicative _ (algebraMapNeZero_7 ht) (hvImpl t) ht 1
  rw [zpow_one] at this
  rw [this, ← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
  change toLex ((0:ℝ), (-1:ℤ)) < toLex (0, 0)
  rw [Prod.Lex.toLex_lt_toLex]
  right; exact ⟨rfl, by norm_num⟩

theorem aevalEqC (hvImpl : ∀ g, logLeNatAbs (v g) = 0) (ht : primrecSucc (v t) = 1) {g : F} (hg : g ≠ 0) :
    v g = v t ^ primrecSucc (v g) := by
  rw [powEqMultiplicative _ (algebraMapNeZero_7 ht) (hvImpl t) ht, ← multiplicativeIdentity_6 _ ((map_ne_zero v).mpr hg) (hvImpl g)]

theorem valuationIffComap (hvImpl : ∀ g, logLeNatAbs (v g) = 0) (ht : primrecSucc (v t) = 1) {g : F} (hg : g ≠ 0) (n : ℤ) :
    v g ≤ v t ^ n ↔ n ≤ primrecSucc (v g) := by
  rw [aevalEqC hvImpl ht hg, zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.mpr (algebraMapNeZero_7 ht))
      (oneStrictBound_119 hvImpl ht),
    ← aevalEqC hvImpl ht hg]

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ} {t : F}

structure padicAlgCl (D : Derivation K F F) (δ q : F → F) (v : Valuation F Γ) (t : F) : Prop where
  wIdentity_5 : ∀ g, logLeNatAbs (v g) = 0
  ht : primrecSucc (v t) = 1
  hD : ∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → 0 ≤ primrecSucc (v (D g))) ∧ -1 ≤ primrecSucc (v (D g)) - primrecSucc (v g)
  hδ : ∀ g, v (δ g) ≤ v g
  hq : ∀ g, v (q g) ≤ v g ^ 2
  two : v 2 = 1

section
variable (ht : primrecSucc (v t) = 1) (hvImpl : ∀ g, logLeNatAbs (v g) = 0)
include ht hvImpl

theorem boundedDegreeRename_2 {x y : F} {a b : ℤ} (hx : v x ≤ v t ^ a) (hy : v y ≤ v t ^ b) :
    v (x * y) ≤ v t ^ (a + b) := by
  rw [map_mul, zpow_add₀ (algebraMapNeZero_7 ht)]; exact mul_le_mul' hx hy

theorem logMax_2 {x : F} {a b : ℤ} (hx : v x ≤ v t ^ a) (hb : b ≤ a) : v x ≤ v t ^ b :=
  hx.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.mpr (algebraMapNeZero_7 ht)) (oneStrictBound_119 hvImpl ht).le hb)

theorem boundedDegreePolynomial {x y : F} {a b c : ℤ} (hx : v x ≤ v t ^ a) (hy : v y ≤ v t ^ b) (ha : c ≤ a)
    (hb : c ≤ b) :
    v (x + y) ≤ v t ^ c :=
  v.map_add_le (logMax_2 ht hvImpl hx ha) (logMax_2 ht hvImpl hy hb)

theorem powIdentity_2 {x y : F} {a b c : ℤ} (hx : v x ≤ v t ^ a) (hy : v y ≤ v t ^ b) (ha : c ≤ a)
    (hb : c ≤ b) :
    v (x - y) ≤ v t ^ c :=
  v.map_sub_le (logMax_2 ht hvImpl hx ha) (logMax_2 ht hvImpl hy hb)

theorem equivPerm_5 {x : F} {a : ℤ} (hx : v x ≤ v t ^ a) (n : ℕ) : v (x ^ n) ≤ v t ^ (n * a) := by
  rw [map_pow, mul_comm, zpow_mul, zpow_natCast]
  exact pow_le_pow_left₀ zero_le hx n

theorem primrecSuccBound_23 {g : F} (hg : g ≠ 0) : v g ≤ v t ^ primrecSucc (v g) := le_of_eq (aevalEqC hvImpl ht hg)

theorem primrecSuccBound_5 {g : F} (hg : g ≠ 0) : v g⁻¹ ≤ v t ^ (-primrecSucc (v g)) := by
  rw [map_inv₀, aevalEqC hvImpl ht hg, zpow_neg, primrecSuccEqN_2 hvImpl ht]

end

variable {D : Derivation K F F} {δ q : F → F}

theorem discriminantDeriv (e : padicAlgCl D δ q v t) {x : F} {a : ℤ} (hx : v x ≤ v t ^ a) : v (x / 2) ≤ v t ^ a := by
  rw [map_div₀, e.two, div_one]; exact hx

theorem powBoundInProof_293 (e : padicAlgCl D δ q v t) (g : F) : v (δ g / g) ≤ v t ^ (0 : ℤ) := by
  rw [zpow_zero, map_div₀]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr hg))).mpr (e.hδ g)

theorem mulSumProdUnivTwo (e : padicAlgCl D δ q v t) (g : F) : v (q g / g ^ 2) ≤ v t ^ (0 : ℤ) := by
  rw [zpow_zero, map_div₀]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr (pow_ne_zero 2 hg)))).mpr
    (by rw [map_pow]; exact e.hq g)

theorem subringIdentityLePow (e : padicAlgCl D δ q v t) {g : F} (hg : g ≠ 0) (n : ℤ) (hn : 1 ≤ n ∨ (0 ≤ n ∧ primrecSucc (v g) = 0)) :
    v (subringIdentity D g) ≤ v t ^ (-n) := by
  unfold subringIdentity
  by_cases hCastSuccIdentity : D g = 0
  · simp [hCastSuccIdentity]
  have h12 := e.hD g hCastSuccIdentity
  rw [map_div₀, aevalEqC e.wIdentity_5 e.ht hCastSuccIdentity, aevalEqC e.wIdentity_5 e.ht hg, ← zpow_sub₀ (algebraMapNeZero_7 e.ht)]
  apply zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.mpr (algebraMapNeZero_7 e.ht)) (oneStrictBound_119 e.wIdentity_5 e.ht).le
  rcases hn with hn | ⟨hn, h0⟩
  · omega
  · have := h12.1 (by omega); omega

theorem powBoundInProof_1087 (e : padicAlgCl D δ q v t) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {n : ℤ}
    (h1 : v (subringIdentity D g) ≤ v t ^ (-n)) (h2 : v (subringIdentity D h) ≤ v t ^ (-n)) : v (jjImpl D δ g h) ≤ v t ^
        (-n) := by
  have : jjImpl D δ g h = (δ g / g * subringIdentity D h - δ h / h * subringIdentity D g) / 2 := by
    unfold jjImpl symbol subringIdentity; field_simp
  rw [this]
  refine discriminantDeriv e (powIdentity_2 e.ht e.wIdentity_5 (boundedDegreeRename_2 e.ht e.wIdentity_5 (powBoundInProof_293 e g) h2) (boundedDegreeRename_2 e.ht e.wIdentity_5
      (powBoundInProof_293 e h) h1) ?_ ?_) <;> omega

theorem powBoundInProof_717 (e : padicAlgCl D δ q v t) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {n : ℤ}
    (h1 : v (subringIdentity D g) ≤ v t ^ (-n)) (h2 : v (subringIdentity D h) ≤ v t ^ (-n)) :
    v (natDegreeIdentity D δ q g h) ≤ v t ^ (-n + -n) := by
  have hj := powBoundInProof_1087 e hg hh h1 h2
  unfold natDegreeIdentity
  have ht := e.ht; have hvImpl := e.wIdentity_5
  refine boundedDegreePolynomial (c := -n + -n) ht hvImpl (boundedDegreePolynomial (c := -n + -n) ht hvImpl (boundedDegreePolynomial (c := -n + -n) ht hvImpl (equivPerm_5 ht hvImpl hj 2)
    (boundedDegreeRename_2 ht hvImpl (mulSumProdUnivTwo e g) (equivPerm_5 ht hvImpl h2 2)) ?_ ?_) (boundedDegreeRename_2 ht hvImpl (mulSumProdUnivTwo e h) (equivPerm_5 ht hvImpl h1 2)) ?_ ?_)
    (boundedDegreeRename_2 ht hvImpl h1 h2) ?_ ?_ <;> push_cast <;> omega

end

section

variable {F : Type} [Field F]

theorem monoIdentity_7 {L : List F} {x : F} (hx : x ∈ L) {N : ℕ} (n : ℤ) (hn : |n| ≤ N) :
    x ^ n ∈ univImage N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then n else 0, fun j => ?_, ?_⟩
  · show |(if j = i then n else 0)| ≤ _
    split_ifs <;> simp [hn]
  · rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp

theorem monoEqSubmodule_3 {L : List F} (e : Fin L.length → ℤ) (h : ∏ i, L.get i ^ e i ≠ 0)
    (i : Fin L.length)
    (hi : L.get i = 0) : e i = 0 := by
  by_contra he
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; exact zero_zpow _ he))

theorem monoIdentity_3 {L : List F} {a b : ℕ} {g h : F} (hg : g ∈ univImage a L) (hh : h ∈ univImage b L)
    (g0Impl : g ≠ 0)
    (h0 : h ≠ 0) : g * h ∈ univImage (a + b) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨e', heImpl, rfl⟩ := hh
  refine ⟨e + e', fun i => ?_, ?_⟩
  · simp only [Pi.add_apply]; push_cast
    exact (abs_add_le _ _).trans (add_le_add (he i) (heImpl i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases eq_or_ne (L.get i) 0 with hi | hi
    · simp [monoEqSubmodule_3 e g0Impl i hi, monoEqSubmodule_3 e' h0 i hi]
    · simp only [Pi.add_apply]; rw [zpow_add₀ hi]

theorem localResolutionDataMatrix {L : List F} {a b : ℕ} (hab : a ≤ b) {g : F}
    (hg : g ∈ univImage a L) : g ∈ univImage b L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast hab), rfl⟩

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}

theorem addGtMonomial {x : F} (hx : x ∈ L) : x ∈ univImage 400 L := by
  have := monoIdentity_7 hx (N := 400) 1 (by norm_num)
  rwa [zpow_one] at this

theorem primrecSuccIdentity_5 (hvImpl : ∀ g, logLeNatAbs (v g) = 0) (ht : primrecSucc (v t) = 1) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    primrecSucc (v (x / y)) = primrecSucc (v x) - primrecSucc (v y) := by
  rw [map_div₀, aevalEqC hvImpl ht hx, aevalEqC hvImpl ht hy, ← zpow_sub₀ (algebraMapNeZero_7 ht)]
  simp only [primrecSuccEqN_2 hvImpl ht]

theorem submatrixLeTrace (hvImpl : ∀ g, logLeNatAbs (v g) = 0) (ht : primrecSucc (v t) = 1)
    (hT : ∀ g ∈ univImage 400 L, primrecSucc (w g) = primrecSucc (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {x y : F} (hx : x ∈ L) (hy : y ∈ L) (x0 : x ≠ 0) (y0Impl : y ≠ 0) (hxy : w x ≤ w y) :
    primrecSucc (v y) ≤ primrecSucc (v x) := by
  have hm : x * y ^ (-1 : ℤ) ∈ univImage 400 L := by
    have := monoIdentity_3 (monoIdentity_7 hx (N := 1) 1 (by norm_num)) (monoIdentity_7 hy (N := 1) (-1)
        (by norm_num))
      (zpow_ne_zero _ x0) (zpow_ne_zero _ y0Impl)
    rw [zpow_one] at this
    exact localResolutionDataMatrix (by norm_num) this
  have hw : w (x * y ^ (-1 : ℤ)) ≤ 1 := by
    rw [map_mul, map_zpow₀, zpow_neg_one, ← div_eq_mul_inv]
    exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero w).mpr y0Impl))).mpr hxy
  have hv1 := (hT _ hm).2 hw
  rw [map_mul, map_zpow₀, zpow_neg_one, ← div_eq_mul_inv,
    div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr y0Impl))] at hv1
  rwa [aevalEqC hvImpl ht y0Impl, valuationIffComap hvImpl ht x0] at hv1

theorem trdegIdentity (hT : ∀ g ∈ univImage 400 L, primrecSucc (w g) = primrecSucc (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {x y : F} (hx : x ∈ L) (hy : y ∈ L) (hxy : w x = w y) : primrecSucc (v x) = primrecSucc (v y) := by
  rw [← (hT x (addGtMonomial hx)).1, ← (hT y (addGtMonomial hy)).1, hxy]

theorem existsValuationAlgebraMap (hvImpl : ∀ g, logLeNatAbs (v g) = 0) (ht : primrecSucc (v t) = 1)
    (hT : ∀ g ∈ univImage 400 L, primrecSucc (w g) = primrecSucc (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {X : F} (hX : X ∈ univImage 400 L) (xNeZeroIsHomogeneousXNotMem : X ≠ 0) {N : ℤ} (hN : v X ≤ v t ^ N) : N ≤ primrecSucc (w X) := by
  rw [(hT X hX).1]; exact (valuationIffComap hvImpl ht xNeZeroIsHomogeneousXNotMem N).mp hN

theorem powMemUnivImage_4 (u : Fin 4 → F) (hu : ∀ i, u i ∈ L) (u0 : ∀ i, u i ≠ 0) {M : F} (hM : M ∈ L)
    (M0 : M ≠ 0)
    (k : ℕ) (hk : k ≤ 8) :
    u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) * u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * M ^ (7 : ℤ) * u 0 ^ (-(k : ℤ))
      ∈ univImage 400 L := by
  have s := fun i (n : ℤ) => monoIdentity_7 (hu i) (N := n.natAbs) n (by simp)
  have z := fun i (n : ℤ) => zpow_ne_zero n (u0 i)
  have h := monoIdentity_3 (monoIdentity_3 (monoIdentity_3 (monoIdentity_3 (monoIdentity_3 (s 0 2) (s 1 2) (z 0 2) (z 1 2))
      (s 2 2)
    (by simp [u0]) (z 2 2)) (s 3 2) (by simp [u0]) (z 3 2))
    (monoIdentity_7 hM (N := 7) 7 (by norm_num)) (by simp [u0]) (zpow_ne_zero _ M0)) (s 0 (-(k : ℤ)))
    (by simp [u0, M0]) (z 0 _)
  exact localResolutionDataMatrix (by simp; omega) h

theorem subDivisibility_14 (m : Fin 4 → ℤ) (h1 : 7 ∣ m 1 - m 0) (h2 : 7 ∣ m 2 - m 0) (h3 : 7 ∣ m 3 - m 0) :
    ∀ i j, 7 ∣ m i - m j := by
  have h : ∀ i, 7 ∣ m i - m 0 := by
    intro i; fin_cases i
    · simp
    · exact h1
    · exact h2
    · exact h3
  intro i j
  have := dvd_sub (h i) (h j)
  rwa [sub_sub_sub_cancel_right] at this

theorem addIdentity_976 (m : Fin 4 → ℤ) (h : ∃ j, ∀ i, m i = m j ∨ m j + 7 ≤ m i) :
    ∃ scaledMinorValuationRatio, (m 0 = scaledMinorValuationRatio ∨ scaledMinorValuationRatio + 7 ≤ m 0) ∧ (m 1 = scaledMinorValuationRatio ∨ scaledMinorValuationRatio + 7 ≤ m 1) ∧ (m 2 = scaledMinorValuationRatio ∨ scaledMinorValuationRatio + 7 ≤ m 2) ∧
      (m 3 = scaledMinorValuationRatio ∨ scaledMinorValuationRatio + 7 ≤ m 3) ∧ (m 0 = scaledMinorValuationRatio ∨ m 1 = scaledMinorValuationRatio ∨ m 2 = scaledMinorValuationRatio ∨ m 3 = scaledMinorValuationRatio) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨m j, hj 0, hj 1, hj 2, hj 3, ?_⟩
  fin_cases j <;> simp

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem primrecSuccIdentity_227 (hvImpl : ∀ g, logLeNatAbs (v g) = 0) (ht : primrecSucc (v t) = 1) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    primrecSucc (v (-x / y)) = primrecSucc (v x) - primrecSucc (v y) := by
  rw [neg_div, Valuation.map_neg, primrecSuccIdentity_5 hvImpl ht hx hy]

theorem subringIdentityLePrimrecSucc (e : padicAlgCl D δ q v t) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v (subringIdentity D (x / y)) ≤ v t ^ (-(if primrecSucc (v x) = primrecSucc (v y) then 0 else 1 : ℤ)) := by
  apply subringIdentityLePow e (div_ne_zero hx hy)
  split_ifs with h
  · right; rw [primrecSuccIdentity_5 e.wIdentity_5 e.ht hx hy]; omega
  · left; rfl

theorem subringIdentityLePrimrecSucc_2 (e : padicAlgCl D δ q v t) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v (subringIdentity D (-x / y)) ≤ v t ^ (-(if primrecSucc (v x) = primrecSucc (v y) then 0 else 1 : ℤ)) := by
  have : subringIdentity D (-x / y) = subringIdentity D (x / y) := by
    unfold subringIdentity; rw [neg_div, map_neg, neg_div_neg_eq]
  rw [this]; exact subringIdentityLePrimrecSucc e hx hy

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem primrecSuccNonneg_54 (e : padicAlgCl D δ q v t) (hT : ∀ g ∈ univImage 400 L, primrecSucc (w g) = primrecSucc (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0) (hL : ∀ i, u i ∈ L) (hM : prodMemF D δ q u ∈ L)
    (hmax : w (u 0) = maxCoordinateValuation w u)
    (isIntegralInProof_181 : ∃ j, ∀ i, primrecSucc (v (u i)) = primrecSucc (v (u j)) ∨ primrecSucc (v (u j)) + 7 ≤ primrecSucc (v (u i)))
    (hX : (∏ i, u i) ^ 2 * (prodMemF D δ q u / u 0) ^ 7 / u 0 ≠ 0) :
    0 ≤ primrecSucc (w ((∏ i, u i) ^ 2 * (prodMemF D δ q u / u 0) ^ 7 / u 0)) ∧
    (primrecSucc (w ((∏ i, u i) ^ 2 * (prodMemF D δ q u / u 0) ^ 7 / u 0)) = 0 →
      ∀ i j, 7 ∣ primrecSucc (v (u i)) - primrecSucc (v (u j))) := by
  have hvImpl := e.wIdentity_5; have ht := e.ht
  have hM0Impl : prodMemF D δ q u ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1 : (∏ i, u i) ^ 2 * (prodMemF D δ q u / u 0) ^ 7 / u 0 = u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) *
      u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * prodMemF D δ q u ^ (7 : ℤ) * u 0 ^ (-((8 : ℕ) : ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2 : (∏ i, u i) ^ 2 * (prodMemF D δ q u / u 0) ^ 7 / u 0 =
      u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * prodMemF D δ q u ^ 7 * (u 0)⁻¹ ^ 8 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm : (∏ i, u i) ^ 2 * (prodMemF D δ q u / u 0) ^ 7 / u 0 ∈ univImage 400 L := by
    rw [h1]; exact powMemUnivImage_4 u hL hNeInProof hM hM0Impl 8 (by norm_num)
  have hminImpl : ∀ j, primrecSucc (v (u 0)) ≤ primrecSucc (v (u j)) := fun j =>
    submatrixLeTrace hvImpl ht hT (hL j) (hL 0) (hNeInProof j) (hNeInProof 0)
      (hmax ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  obtain ⟨scaledMinorValuationRatio, a0, a1, a2, a3, aaImpl⟩ := addIdentity_976 (fun i => primrecSucc (v (u i))) isIntegralInProof_181
  have m1 := hminImpl 1; have prodEqMul := hminImpl 2; have maxLeMaxRightMap := hminImpl 3
  set n : ℤ := if primrecSucc (v (u 1)) = primrecSucc (v (u 3)) ∧ primrecSucc (v (u 2)) = primrecSucc (v (u 3)) then 0 else 1 with hn
  have hn' : (n = 0 ∧ primrecSucc (v (u 1)) = primrecSucc (v (u 3)) ∧ primrecSucc (v (u 2)) = primrecSucc (v (u 3))) ∨ n = 1 := by
    rw [hn]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have hf : v (prodMemF D δ q u) ≤ v t ^ (-n + -n) := by
    unfold prodMemF
    refine powBoundInProof_717 e (div_ne_zero (neg_ne_zero.mpr (hNeInProof 1)) (hNeInProof 3))
      (div_ne_zero (neg_ne_zero.mpr (hNeInProof 2)) (hNeInProof 3))
      (logMax_2 ht hvImpl (subringIdentityLePrimrecSucc_2 e (hNeInProof 1) (hNeInProof 3)) ?_) (logMax_2 ht hvImpl (subringIdentityLePrimrecSucc_2 e (hNeInProof 2) (hNeInProof 3)) ?_)
    · split_ifs <;> omega
    · split_ifs <;> omega
  have hb := boundedDegreeRename_2 ht hvImpl (boundedDegreeRename_2 ht hvImpl (boundedDegreeRename_2 ht hvImpl (boundedDegreeRename_2 ht hvImpl (boundedDegreeRename_2 ht hvImpl (equivPerm_5 ht hvImpl (primrecSuccBound_23 ht hvImpl (hNeInProof 0)) 2)
    (equivPerm_5 ht hvImpl (primrecSuccBound_23 ht hvImpl (hNeInProof 1)) 2)) (equivPerm_5 ht hvImpl (primrecSuccBound_23 ht hvImpl (hNeInProof 2)) 2))
    (equivPerm_5 ht hvImpl (primrecSuccBound_23 ht hvImpl (hNeInProof 3)) 2)) (equivPerm_5 ht hvImpl hf 7)) (equivPerm_5 ht hvImpl (primrecSuccBound_5 ht hvImpl (hNeInProof 0)) 8)
  rw [← h2] at hb
  have hfin := existsValuationAlgebraMap hvImpl ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => subDivisibility_14 (fun i => primrecSucc (v (u i))) ?_ ?_ ?_⟩ <;> omega

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem primrecSuccNonneg_28 (e : padicAlgCl D δ q v t) (hT : ∀ g ∈ univImage 400 L, primrecSucc (w g) = primrecSucc (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0) (hL : ∀ i, u i ∈ L)
    (hM : u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + subringIdentity D (u 1 / u 3) * gam D u / u 2 ∈ L)
    (memAppendLeft : w (u 2) = maxCoordinateValuation w u) (memAppendLeft_2 : w (u 3) = maxCoordinateValuation w u)
    (isIntegralInProof_181 : ∃ j, ∀ i, primrecSucc (v (u i)) = primrecSucc (v (u j)) ∨ primrecSucc (v (u j)) + 7 ≤ primrecSucc (v (u i)))
    (hX : (∏ i, u i) ^ 2 *
      (u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + subringIdentity D
          (u 1 / u 3) * gam D u / u 2) ^ 7 / u 0 ≠ 0) :
    0 ≤ primrecSucc (w ((∏ i, u i) ^ 2 *
      (u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + subringIdentity D
          (u 1 / u 3) * gam D u / u 2) ^ 7 / u 0)) ∧
    (primrecSucc (w ((∏ i, u i) ^ 2 *
      (u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + subringIdentity D
          (u 1 / u 3) * gam D u / u 2) ^ 7 / u 0)) = 0 →
      ∀ i j, 7 ∣ primrecSucc (v (u i)) - primrecSucc (v (u j))) := by
  have hvImpl := e.wIdentity_5; have ht := e.ht
  set M := u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + subringIdentity D
      (u 1 / u 3) * gam D u / u 2 with hMdefImpl
  have hM0Impl : M ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1 : (∏ i, u i) ^ 2 * M ^ 7 / u 0 = u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) *
      u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * M ^ (7 : ℤ) * u 0 ^ (-((1 : ℕ) : ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2 : (∏ i, u i) ^ 2 * M ^ 7 / u 0 =
      u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * M ^ 7 * (u 0)⁻¹ ^ 1 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm : (∏ i, u i) ^ 2 * M ^ 7 / u 0 ∈ univImage 400 L := by
    rw [h1]; exact powMemUnivImage_4 u hL hNeInProof hM hM0Impl 1 (by norm_num)
  have hminImpl : ∀ j, primrecSucc (v (u 2)) ≤ primrecSucc (v (u j)) := fun j =>
    submatrixLeTrace hvImpl ht hT (hL j) (hL 2) (hNeInProof j) (hNeInProof 2)
      (memAppendLeft ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  have hminImpl_2 : ∀ j, primrecSucc (v (u 3)) ≤ primrecSucc (v (u j)) := fun j =>
    submatrixLeTrace hvImpl ht hT (hL j) (hL 3) (hNeInProof j) (hNeInProof 3)
      (memAppendLeft_2 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  obtain ⟨scaledMinorValuationRatio, a0, a1, a2, a3, aaImpl⟩ := addIdentity_976 (fun i => primrecSucc (v (u i))) isIntegralInProof_181
  have m0 := hminImpl 0; have m1 := hminImpl 1; have maxLeMaxRightMap := hminImpl 3; have prodEqMul := hminImpl_2 2
  have hMulMemAdjoin : prodMemF D δ q (u ∘ Equiv.swap 0 2) = natDegreeIdentity D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    simp [prodMemF, Equiv.swap_apply_of_ne_of_ne]
  set n1 : ℤ := if primrecSucc (v (u 1)) = primrecSucc (v (u 3)) ∧ primrecSucc (v (u 0)) = primrecSucc (v (u 3)) then 0 else 1 with hn1
  have hLeTransIdentity_3 : (n1 = 0 ∧ primrecSucc (v (u 1)) = primrecSucc (v (u 3)) ∧ primrecSucc (v (u 0)) = primrecSucc (v (u 3))) ∨ n1 = 1 := by
    rw [hn1]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set n2Impl : ℤ := if primrecSucc (v (u 1)) = primrecSucc (v (u 3)) then 0 else 1 with hn2
  have hStepIdentity_5 : (n2Impl = 0 ∧ primrecSucc (v (u 1)) = primrecSucc (v (u 3))) ∨ n2Impl = 1 := by
    rw [hn2]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set toNNRealSubmodule : ℤ := if primrecSucc (v (u 0)) = primrecSucc (v (u 1)) then 0 else 1 with hn3
  have hPrimrecSuccIdentity_47 : (toNNRealSubmodule = 0 ∧ primrecSucc (v (u 0)) = primrecSucc (v (u 1))) ∨ toNNRealSubmodule = 1 := by
    rw [hn3]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have hf : v (prodMemF D δ q (u ∘ Equiv.swap 0 2)) ≤ v t ^ (-n1 + -n1) := by
    rw [hMulMemAdjoin]
    refine powBoundInProof_717 e (div_ne_zero (neg_ne_zero.mpr (hNeInProof 1)) (hNeInProof 3))
      (div_ne_zero (neg_ne_zero.mpr (hNeInProof 0)) (hNeInProof 3))
      (logMax_2 ht hvImpl (subringIdentityLePrimrecSucc_2 e (hNeInProof 1) (hNeInProof 3)) ?_) (logMax_2 ht hvImpl (subringIdentityLePrimrecSucc_2 e (hNeInProof 0) (hNeInProof 3)) ?_)
    · split_ifs <;> omega
    · split_ifs <;> omega
  have coefficientNormInProof : v (u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2) ≤
      v t ^ (primrecSucc (v (u 0)) + (-n1 + -n1) + 2 * -primrecSucc (v (u 2))) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact boundedDegreeRename_2 ht hvImpl (boundedDegreeRename_2 ht hvImpl (primrecSuccBound_23 ht hvImpl (hNeInProof 0)) hf) (equivPerm_5 ht hvImpl (primrecSuccBound_5 ht hvImpl (hNeInProof 2)) 2)
  have hgam : v (gam D u) ≤ v t ^ (-toNNRealSubmodule) := by
    unfold gam
    refine boundedDegreePolynomial ht hvImpl (subringIdentityLePrimrecSucc e (hNeInProof 0) (hNeInProof 1)) (subringIdentityLePrimrecSucc e (hNeInProof 2) (hNeInProof 3)) le_rfl ?_
    split_ifs <;> omega
  have hT2Impl : v (subringIdentity D (u 1 / u 3) * gam D u / u 2) ≤ v t ^ (-n2Impl + -toNNRealSubmodule + -primrecSucc (v (u 2))) := by
    rw [div_eq_mul_inv]
    exact boundedDegreeRename_2 ht hvImpl (boundedDegreeRename_2 ht hvImpl (subringIdentityLePrimrecSucc e (hNeInProof 1) (hNeInProof 3)) hgam) (primrecSuccBound_5 ht hvImpl (hNeInProof 2))
  have hE := boundedDegreePolynomial ht hvImpl coefficientNormInProof hT2Impl (min_le_left _ _) (min_le_right _ _)
  rw [← hMdefImpl] at hE
  have hb := boundedDegreeRename_2 ht hvImpl (boundedDegreeRename_2 ht hvImpl (boundedDegreeRename_2 ht hvImpl (boundedDegreeRename_2 ht hvImpl (boundedDegreeRename_2 ht hvImpl (equivPerm_5 ht hvImpl (primrecSuccBound_23 ht hvImpl (hNeInProof 0)) 2)
    (equivPerm_5 ht hvImpl (primrecSuccBound_23 ht hvImpl (hNeInProof 1)) 2)) (equivPerm_5 ht hvImpl (primrecSuccBound_23 ht hvImpl (hNeInProof 2)) 2))
    (equivPerm_5 ht hvImpl (primrecSuccBound_23 ht hvImpl (hNeInProof 3)) 2)) (equivPerm_5 ht hvImpl hE 7)) (equivPerm_5 ht hvImpl (primrecSuccBound_5 ht hvImpl (hNeInProof 0)) 1)
  rw [← h2] at hb
  have hfin := existsValuationAlgebraMap hvImpl ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => subDivisibility_14 (fun i => primrecSucc (v (u i))) ?_ ?_ ?_⟩ <;> omega

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem primrecSuccNonneg_48 (e : padicAlgCl D δ q v t) (hT : ∀ g ∈ univImage 400 L, primrecSucc (w g) = primrecSucc (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0) (hsum : ∑ i, u i = 0) (h01Impl : u 0 + u 1 ≠ 0)
        (hL : ∀ i, u i ∈ L)
    (hAddMemL : u 0 + u 1 ∈ L) (hM : gam_3 D δ q u ∈ L) (hN : CondSuccCondition D w u)
    (isIntegralInProof_181 : ∃ j, ∀ i, primrecSucc (v (u i)) = primrecSucc (v (u j)) ∨ primrecSucc (v (u j)) + 7 ≤ primrecSucc (v (u i)))
    (hX : (∏ i, u i) ^ 2 * (gam_3 D δ q u / u 0) ^ 7 / u 0 ≠ 0) :
    0 ≤ primrecSucc (w ((∏ i, u i) ^ 2 * (gam_3 D δ q u / u 0) ^ 7 / u 0)) ∧
    (primrecSucc (w ((∏ i, u i) ^ 2 * (gam_3 D δ q u / u 0) ^ 7 / u 0)) = 0 →
      ∀ i j, 7 ∣ primrecSucc (v (u i)) - primrecSucc (v (u j))) := by
  have hvImpl := e.wIdentity_5; have ht := e.ht
  obtain ⟨-, hn1, hn3⟩ := hN
  have hM0Impl : gam_3 D δ q u ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1 : (∏ i, u i) ^ 2 * (gam_3 D δ q u / u 0) ^ 7 / u 0 = u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) *
      u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * gam_3 D δ q u ^ (7 : ℤ) * u 0 ^ (-((8 : ℕ) : ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2 : (∏ i, u i) ^ 2 * (gam_3 D δ q u / u 0) ^ 7 / u 0 =
      u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * gam_3 D δ q u ^ 7 * (u 0)⁻¹ ^ 8 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm : (∏ i, u i) ^ 2 * (gam_3 D δ q u / u 0) ^ 7 / u 0 ∈ univImage 400 L := by
    rw [h1]; exact powMemUnivImage_4 u hL hNeInProof hM hM0Impl 8 (by norm_num)
  obtain ⟨scaledMinorValuationRatio, a0, a1, a2, a3, aaImpl⟩ := addIdentity_976 (fun i => primrecSucc (v (u i))) isIntegralInProof_181
  rw [Fin.sum_univ_four] at hsum
  have hw01 : w (u 0) = w (u 1) := by
    have := w.map_sub_eq_of_lt_right hn1
    rwa [add_sub_cancel_right] at this
  have hMapDivIdentity_3 : w (u 2) = w (u 3) := by
    have h23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    have : w (u 2 + u 3) < w (u 3) := by rw [h23, Valuation.map_neg]; exact hn3
    have := w.map_sub_eq_of_lt_right this
    rwa [add_sub_cancel_right] at this
  have hPermIdentity := trdegIdentity hT (hL 0) (hL 1) hw01
  have epsInProof_12 := trdegIdentity hT (hL 2) (hL 3) hMapDivIdentity_3
  have s1 := submatrixLeTrace hvImpl ht hT hAddMemL (hL 1) h01Impl (hNeInProof 1) hn1.le
  have s3Impl := submatrixLeTrace hvImpl ht hT hAddMemL (hL 3) h01Impl (hNeInProof 3) hn3.le
  set s := primrecSucc (v (u 0 + u 1))
  set instIsUltrametricDistMatrix : ℤ := if primrecSucc (v (u 1)) = primrecSucc (v (u 3)) then 0 else 1 with hnU
  have hPrimrecSuccIdentity_27 : (instIsUltrametricDistMatrix = 0 ∧ primrecSucc (v (u 1)) = primrecSucc (v (u 3))) ∨ instIsUltrametricDistMatrix = 1 := by
    rw [hnU]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set nb : ℤ := if s = primrecSucc (v (u 3)) then 0 else 1 with hnb
  set hLamEqLamSubmodule : ℤ := if primrecSucc (v (u 1)) = primrecSucc (v (u 3)) ∧ s = primrecSucc (v (u 3)) then 0 else 1 with hAddBound_16
  have hFinitePlace : (hLamEqLamSubmodule = 0 ∧ primrecSucc (v (u 1)) = primrecSucc (v (u 3)) ∧ s = primrecSucc (v (u 3))) ∨ hLamEqLamSubmodule = 1 := by
    rw [hAddBound_16]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have hb0Impl : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero h01Impl (hNeInProof 3)
  have hU0Impl : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hNeInProof 1)) (hNeInProof 3)
  have hvb : v ((u 0 + u 1) / u 3) ≤ v t ^ (s - primrecSucc (v (u 3))) := by
    have := primrecSuccBound_23 ht hvImpl hb0Impl; rwa [primrecSuccIdentity_5 hvImpl ht h01Impl (hNeInProof 3)] at this
  have hSubringIdentityEqLam : v (subringIdentity D (-u 1 / u 3)) ≤ v t ^ (-instIsUltrametricDistMatrix) := subringIdentityLePrimrecSucc_2 e (hNeInProof 1) (hNeInProof 3)
  have hSubringIdentityIdentity_3 : v (subringIdentity D ((u 0 + u 1) / u 3)) ≤ v t ^ (-nb) := subringIdentityLePrimrecSucc e h01Impl (hNeInProof 3)
  have hf : v (natDegreeIdentity D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤ v t ^ (-hLamEqLamSubmodule + -hLamEqLamSubmodule) := by
    refine powBoundInProof_717 e hU0Impl hb0Impl (logMax_2 ht hvImpl hSubringIdentityEqLam ?_) (logMax_2 ht hvImpl hSubringIdentityIdentity_3 ?_)
    · simp only [hAddBound_16, hnU]; split_ifs <;> omega
    · simp only [hAddBound_16, hnb]; split_ifs <;> omega
  have hnum := boundedDegreePolynomial ht hvImpl (boundedDegreeRename_2 ht hvImpl (equivPerm_5 ht hvImpl hvb 2) hf)
    (boundedDegreeRename_2 ht hvImpl (boundedDegreeRename_2 ht hvImpl hvb hSubringIdentityEqLam) (powIdentity_2 ht hvImpl hSubringIdentityIdentity_3 hSubringIdentityEqLam (c := -hLamEqLamSubmodule)
             (by simp only [hAddBound_16, hnb]; split_ifs <;> omega)
      (by simp only [hAddBound_16, hnU]; split_ifs <;> omega))) (min_le_left _ _) (min_le_right _ _)
  have h1b : 1 + (u 0 + u 1) / u 3 = -u 2 / u 3 := by
    rw [eq_div_iff (hNeInProof 3), add_mul, div_mul_cancel₀ _ (hNeInProof 3)]; linear_combination hsum
  have hAddIdentity_307 : v (1 + (u 0 + u 1) / u 3) = 1 := by
    rw [h1b, aevalEqC hvImpl ht (div_ne_zero (neg_ne_zero.mpr (hNeInProof 2)) (hNeInProof 3)),
      primrecSuccIdentity_227 hvImpl ht (hNeInProof 2) (hNeInProof 3), epsInProof_12, sub_self, zpow_zero]
  have hA : v (gam_3 D δ q u) ≤ v t ^ (min (2 * (s - primrecSucc (v (u 3))) + (-hLamEqLamSubmodule + -hLamEqLamSubmodule))
      (s - primrecSucc (v (u 3)) + -instIsUltrametricDistMatrix + -hLamEqLamSubmodule)) := by
    unfold gam_3
    simp only
    rw [map_div₀, map_pow, hAddIdentity_307, one_pow, div_one]
    push_cast at hnum
    exact hnum
  have hb := boundedDegreeRename_2 ht hvImpl (boundedDegreeRename_2 ht hvImpl (boundedDegreeRename_2 ht hvImpl (boundedDegreeRename_2 ht hvImpl (boundedDegreeRename_2 ht hvImpl (equivPerm_5 ht hvImpl (primrecSuccBound_23 ht hvImpl (hNeInProof 0)) 2)
    (equivPerm_5 ht hvImpl (primrecSuccBound_23 ht hvImpl (hNeInProof 1)) 2)) (equivPerm_5 ht hvImpl (primrecSuccBound_23 ht hvImpl (hNeInProof 2)) 2))
    (equivPerm_5 ht hvImpl (primrecSuccBound_23 ht hvImpl (hNeInProof 3)) 2)) (equivPerm_5 ht hvImpl hA 7)) (equivPerm_5 ht hvImpl (primrecSuccBound_5 ht hvImpl (hNeInProof 0)) 8)
  rw [← h2] at hb
  have hfin := existsValuationAlgebraMap hvImpl ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => subDivisibility_14 (fun i => primrecSucc (v (u i))) ?_ ?_ ?_⟩ <;> omega

end

end mapOfNatAlgebraMap

theorem mapOfNatAlgebraMap : ForAllDataPrimrecSuccCondition := by
  intro K F _ _ _ _ _ D u arithmeticLevelSeven_35 S q0 q hB hF0 hF isIntegralInProof_181 d k memAppendLeft_3 hValuationLeOne
  obtain ⟨v, hPl, ⟨t, ht⟩, hD, hQParamIdentity, hTr⟩ := memAppendLeft_3
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  have e : mapOfNatAlgebraMap.padicAlgCl D (S.δ d) (q d) v t :=
    { wIdentity_5 := hPl.1, ht := ht, hD := hD, hδ := fun g => (hQParamIdentity g).1, hq := fun g => (hQParamIdentity g).2,
      two := by
        rw [mapOfNatAlgebraMap.aevalEqC hPl.1 ht h2]
        have := hPl.2 2
        rw [map_ofNat] at this
        rw [this, zpow_zero] }
  set L := rangeEqTop D (S.δ d) u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
    fun σ => gamEquiv D (S.δ d) (q d) (u ∘ σ) with hLdef
  have hT : ∀ g ∈ univImage 400 L, primrecSucc (S.w d g) = primrecSucc (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1) := hTr
  have hValueNonneg_33 : ∀ i, u i ∈ L := by
    intro i
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))
  have hL2 : ∀ i j, u i + u j ∈ L := by
    intro i j
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))
  have hL3 : ∀ σ : Equiv.Perm (Fin 4), ∀ x ∈ gamEquiv D (S.δ d) (q d) (u ∘ σ), x ∈ L := by
    intro σ x hx
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨σ, by simp, hx⟩)
  have hMemAppendLeft := isIntegralInProof_181 v hPl ⟨t, ht⟩
  obtain ⟨j1Impl, -, hj1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v
      (u i))
  have hMulEqNNReal_2 : ∀ i, primrecSucc (v (u i)) = primrecSucc (v (u j1Impl)) ∨ primrecSucc (v (u j1Impl)) + 7 ≤ primrecSucc (v (u i)) := by
    intro i; have := hMemAppendLeft i; simp only [valuationIdentity, maxCoordinateValuation, hj1] at this; omega
  obtain ⟨j0Impl, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.w d
      (u i))
  unfold normedFieldEqNorm at hValuationLeOne ⊢
  split_ifs at hValuationLeOne ⊢ with hc
  · obtain ⟨-, hIs⟩ := hc.choose_spec
    set σ := hc.choose.1
    set E := hc.choose.2
    have hne' : ∀ i, (u ∘ σ) i ≠ 0 := fun i => arithmeticLevelSeven_35.ne _
    have hL' : ∀ i, (u ∘ σ) i ∈ L := fun i => hValueNonneg_33 _
    have hsum' : ∑ i, (u ∘ σ) i = 0 := (Equiv.sum_comp σ u).trans arithmeticLevelSeven_35.eq
    have hMapDivIdentity : (u ∘ σ) 0 + (u ∘ σ) 1 ≠ 0 := arithmeticLevelSeven_35.off _ _ (σ.injective.ne (by decide))
    have hPrimrecSuccIdentity_34 : ∃ j, ∀ i, primrecSucc (v ((u ∘ σ) i)) = primrecSucc (v ((u ∘ σ) j)) ∨
        primrecSucc (v ((u ∘ σ) j)) + 7 ≤ primrecSucc (v ((u ∘ σ) i)) :=
      ⟨σ.symm j1Impl, fun i => by simp only [Function.comp, Equiv.apply_symm_apply]; exact hMulEqNNReal_2 (σ i)⟩
    have hX : (∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0 ≠ 0 := by
      intro h; apply hValuationLeOne; simp only [isUnitIffEval]; rw [h]; simp
    have key : 0 ≤ primrecSucc (S.w d ((∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0)) ∧
        (primrecSucc (S.w d ((∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0)) = 0 →
          ∀ i j, 7 ∣ primrecSucc (v ((u ∘ σ) i)) - primrecSucc (v ((u ∘ σ) j))) := by
      rcases hIs with ⟨hN, hE⟩ | ⟨-, ⟨hmax, hE⟩ | ⟨-, hm2Impl, hMBound, hE⟩⟩
      · rw [hE] at hX ⊢
        exact mapOfNatAlgebraMap.primrecSuccNonneg_48 e hT _ hne' hsum' hMapDivIdentity hL' (hL2 _ _) (hL3 σ _
            (by simp [gamEquiv])) hN hPrimrecSuccIdentity_34 hX
      · rw [hE] at hX ⊢
        exact mapOfNatAlgebraMap.primrecSuccNonneg_54 e hT _ hne' hL' (hL3 σ _ (by simp [gamEquiv])) hmax hPrimrecSuccIdentity_34 hX
      · rw [hE] at hX ⊢
        exact mapOfNatAlgebraMap.primrecSuccNonneg_28 e hT _ hne' hL' (hL3 σ _ (by simp [gamEquiv])) hm2Impl hMBound hPrimrecSuccIdentity_34 hX
    have hnuImpl : primrecSucc (isUnitIffEval (S.w d) (u ∘ σ) E) =
        7 * primrecSucc (S.w d ((∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0)) := by
      unfold isUnitIffEval; rw [mapOfNatAlgebraMap.primrecSuccIdentity_2]; push_cast; ring
    rw [hnuImpl]
    refine ⟨by omega, fun h0 i => ?_⟩
    have := key.2 (by omega) (σ.symm i) (σ.symm j0Impl)
    simp only [Function.comp, Equiv.apply_symm_apply] at this
    unfold valuationIdentity maxCoordinateValuation
    rw [hj0, (hT _ (mapOfNatAlgebraMap.addGtMonomial (hValueNonneg_33 i))).1, (hT _ (mapOfNatAlgebraMap.addGtMonomial (hValueNonneg_33 j0Impl))).1]
    exact this
  · exact absurd rfl hValuationLeOne

end Arithmetic.LevelSeven
