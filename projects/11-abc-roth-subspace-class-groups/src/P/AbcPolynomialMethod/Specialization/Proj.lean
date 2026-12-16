import P.AbcPolynomialMethod.Specialization.ArithmeticCondition
import P.AbcPolynomialMethod.WittRootLifting.SubmoduleMemMap
import P.AbcPolynomialMethod.WittRootLifting.SumMemSubmodule

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Polynomial

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private theorem gcongrInProof (hL : elimIdentity_128.PrimeCharPCondition_57) {c c' : ℝ} {a : WittVector p S} (h :
    elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c a)
    (hc : c ≤ c') : elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

private theorem gcongrInProof_2 (hL : elimIdentity_128.PrimeCharPCondition_57) {c c' : ℕ} {a : WittVector p S}
    (h : elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c a)
    (hc : c ≤ c') : elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c' a :=
  gcongrInProof hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
private theorem wittVector_12 (c : ℝ) : elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem castOne (hL : elimIdentity_128.PrimeCharPCondition_57) (l : η) : elimIdentity_128.CoeffSubmoduleCondition_2 p K n x
    ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l

private theorem wittVector_27 (hL : elimIdentity_128.PrimeCharPCondition_57) (c : ℕ) (m : ℤ) :
    elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c (m : WittVector p S) :=
  gcongrInProof hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

private theorem arithmeticFixedDegree (hL : elimIdentity_128.PrimeCharPCondition_57) {c : ℕ} {a b : WittVector p S} (ha :
    elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c a)
    (hb : elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c b) : elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

private theorem arithmeticFixedDegree_4 (hL : elimIdentity_128.PrimeCharPCondition_57) {c : ℕ} {a : WittVector p S} (ha :
    elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c a) :
    elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2

private theorem lenInProof (hL : elimIdentity_128.PrimeCharPCondition_57) {c c' : ℕ} {a b : WittVector p S}
    (ha : elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c a)
    (hb : elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c' b) : elimIdentity_128.CoeffSubmoduleCondition_2 p K n x (c + c' : ℕ) (a *
        b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

private theorem sumMembership_4 (hL : elimIdentity_128.PrimeCharPCondition_57) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S)
    (h : ∀ i ∈ s, elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c (f i)) : elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c (∑ i ∈
        s, f i) :=
  Finset.sum_induction f (elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c)
      (fun _ _ => arithmeticFixedDegree hL) (wittVector_12 _) h

private theorem wittVectorSucc (hL : elimIdentity_128.PrimeCharPCondition_57) {c : ℕ} {a : WittVector p S} (ha :
    elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c a)
    (m : ℕ) :
    elimIdentity_128.CoeffSubmoduleCondition_2 p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using wittVector_27 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact lenInProof hL ih ha

private theorem evalInProof_3 (hL : elimIdentity_128.PrimeCharPCondition_57) {c D : ℕ} (q : (WittVector p S)[X]) (θ :
    WittVector p S)
    (hq : ∀ m, elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c (q.coeff m)) (hθ : elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c
        θ) (hD : q.natDegree ≤ D) :
    elimIdentity_128.CoeffSubmoduleCondition_2 p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine sumMembership_4 hL _ _ fun m hm => gcongrInProof_2 hL
      (lenInProof hL (hq m) (wittVectorSucc hL hθ m)) ?_
  have hm' : m + 1 ≤ D + 1 := Finset.mem_range.1 hm
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ hm'

omit [CharP K p] in
private theorem wittVectorTeichmuller_2 {c : ℝ} {a : WittVector p S} (h : elimIdentity_128.CoeffSubmoduleCondition_2 p K n x
    c a) :
    elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]; exact Submodule.zero_mem _

end Laws

section Roots
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}

private theorem wittVectorEqCoeff_9 {R : Type} [CommRing R] (a : WittVector p R) :
    WittVector.constantCoeff a = a.coeff 0 := rfl

private theorem coeffIdentity_31 {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← wittVectorEqCoeff_9, map_pow, wittVectorEqCoeff_9]

private abbrev proj (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)

private abbrev wittVector_3 : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)

private theorem coeffEqProj (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (proj i a).coeff j := by
  simp [WittVector.map_coeff]

private theorem wIdentity_3 {a b : WittVector p (Fin N → Ω)} (h : ∀ i, proj i a = proj i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [coeffEqProj, coeffEqProj, h]

private theorem projEqA (i : Fin N) (a : WittVector p Ω) : proj i (wittVector_3 a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem projIdentity_9 (i : Fin N) (f : Fin N → WittVector p Ω) :
    proj i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem projEqEval (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    proj i ((q.map wittVector_3).eval t) = q.eval (proj i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (proj (p := p) (Ω := Ω) i).comp (wittVector_3 (p := p) (Ω := Ω) (N := N)) = RingHom.id _ :=
      RingHom.ext (projEqA i)
  rw [this, Polynomial.map_id]

private theorem evalIdentity_76 (q : (WittVector p Ω)[X]) {a b : WittVector p Ω}
    (h : a.coeff 0 = b.coeff 0) :
    (q.eval a).coeff 0 = (q.eval b).coeff 0 := by
  have ha : (q.eval a).coeff 0 = (q.map WittVector.constantCoeff).eval (a.coeff 0) := by
    rw [eval_map, ← wittVectorEqCoeff_9 a, eval₂_at_apply]; rfl
  have hb : (q.eval b).coeff 0 = (q.map WittVector.constantCoeff).eval (b.coeff 0) := by
    rw [eval_map, ← wittVectorEqCoeff_9 b, eval₂_at_apply]; rfl
  rw [ha, hb, h]

private theorem wittVectorEqCoeff_8 {M : ℕ} (c : Fin (M + 1) → WittVector p Ω)
    (I : WittVector p (Fin N → Ω))
    (i : Fin N) : (∑ j : Fin (M + 1), wittVector_3 (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← wittVectorEqCoeff_9, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, wittVectorEqCoeff_9, wittVectorEqCoeff_9,
      WittVector.map_coeff]
  rfl

end Roots

private theorem sumEqZ {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F)
    (ht : t ≠ 0)
    (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) : ∑ j : Fin (M + 1),
        c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring

section Bounds

private theorem powBoundInProof_440 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (x : ℕ) : (x + 2) ^ 3 ≤
    G x := by
  refine le_trans ?_ (hG.2 x)
  have h3 : 3 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2)
  calc (x + 2) ^ 3 ≤ (a + x + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3

private theorem addBound_231 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (x : ℕ) : x + 2 ≤ G x :=
  le_trans (Nat.le_self_pow (by norm_num) _) (powBoundInProof_440 hG x)

private theorem xLePow_11 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (i x : ℕ) : x ≤ G^[i] x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_trans (Nat.le_add_right _ 2) (addBound_231 hG _))

private theorem addBound_158 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatrixTranslateIsSymmPhaseCases a G G') {N M k c₂ c₄ : ℕ}
    (h₂ : c₂ ≤ G (N + 2)) (h₄ : c₄ ≤ G (1 + (1 + M * c₂ + M * (N + 2)))) :
    c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G' (N + M + k) := by
  obtain ⟨hG, hG'⟩ := hS
  have hc := powBoundInProof_440 hG
  have hx := addBound_231 hG
  set b := N + M + k with hb
  set y₁ := G b
  set y₂ := G y₁
  set y₃ := G y₂
  set y₄ := G y₃
  have e₁ := hx b
  have e₂ := hx y₁
  have e₃ := hx y₂
  have e₄ := hx y₃
  have hc₂ : c₂ ≤ y₂ := h₂.trans (hG.1 (by omega))
  have ht : 1 + (1 + M * c₂ + M * (N + 2)) ≤ y₃ := by
    have hM : M ≤ y₂ := by omega
    have hN : N + 2 ≤ y₂ := by omega
    have m₁ : M * c₂ ≤ y₂ * y₂ := Nat.mul_le_mul hM hc₂
    have m₂ : M * (N + 2) ≤ y₂ * y₂ := Nat.mul_le_mul hM hN
    have toIntegerInProof := hc y₂
    nlinarith
  have hc₄ : c₄ ≤ y₄ := h₄.trans (hG.1 ht)
  have hfin : c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G y₄ := by
    have hk : k ≤ y₄ := by omega
    have hN : N + 4 ≤ y₄ + 4 := by omega
    have m₁ : c₄ * k ≤ y₄ * y₄ := Nat.mul_le_mul hc₄ hk
    have m₂ : (N + 4) * (c₄ * k + 1) ≤ (y₄ + 4) * (y₄ * y₄ + 1) := Nat.mul_le_mul hN (by omega)
    have toIntegerInProof := hc y₄
    nlinarith
  have h5 : G y₄ = G^[5] b := rfl
  have h9Impl : G^[5] b ≤ G^[9] b := by
    rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
    exact hG.1.iterate 5 (xLePow_11 hG 4 b)
  rw [h5] at hfin
  exact hfin.trans (h9Impl.trans (hG' b))

end Bounds

theorem addBoundSuccPos : ArithmeticCondition_31 := by
  intro a G G' hS hR N M n k hna hn
  obtain ⟨c₂, hWittVector_22, hc₂⟩ := hR N 2 n hna
  obtain ⟨c₄, hWittVector_24, hc₄⟩ := hR 1 (1 + M * c₂ + M * (N + 2)) n hna
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), addBound_158 hS hWittVector_22 hWittVector_24,
      Nat.succ_pos _, ?_⟩
  intro p hp K hK hKpImpl η ζ Ω mvPowerSeriesPderiv hKInclusion_2 x ε Z b R hw hx hZImpl aevalCoeff_5
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have hCoeffLeN : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, hvImpl⟩ : ∃ v : Fin N → Ω, v = fun i => (elimIdentity_128.derivativeEval ε i).coeff 0 := ⟨_, rfl⟩
  have hMulIdentity_28 : ∀ i, v i = d i * e i := fun i => by
    simp only [hvImpl, hd, he, elimIdentity_128.derivativeEval, ← hg, WittVector.mul_coeff_zero]
  have hv0Impl : ∀ i, v i ≠ 0 := fun i => by rw [hvImpl]; exact hw i
  have hd0Impl : ∀ i, d i ≠ 0 := fun i => by
    have h := hv0Impl i; rw [hMulIdentity_28 i] at h; exact left_ne_zero_of_mul h
  have he0 : ∀ i, e i ≠ 0 := fun i => by
    have h := hv0Impl i; rw [hMulIdentity_28 i] at h; exact right_ne_zero_of_mul h
  obtain ⟨u₀, minimalPeriodInProof⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, minimalPeriodInProof]; exact mul_inv_cancel₀ (hv0Impl i)
  have hcoefImpl : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, elimIdentity_128.CoeffSubmoduleCondition_2 p K n F ((1 : ℕ) : ℝ) (wittVector_3 (x l))) →
        ∀ m, elimIdentity_128.CoeffSubmoduleCondition_2 p K n F ((1 : ℕ) : ℝ) ((g.map wittVector_3).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · have h1 : g.coeff N = 1 := by have h := hgm.coeff_natDegree; rwa [hCoeffLeN] at h
      rw [hm, h1, map_one]
      simpa using wittVector_27 (K := K)   (n := n) (x := F) elimIdentity_128.monotoneOneMul 1 1
    · rw [coeff_eq_zero_of_natDegree_lt (hCoeffLeN ▸ hm), map_zero]; exact wittVector_12 _
  have hWittVector_3 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, elimIdentity_128.CoeffSubmoduleCondition_2 p K n F ((1 : ℕ) : ℝ) (wittVector_3 (x l))) →
        ∀ m, elimIdentity_128.CoeffSubmoduleCondition_2 p K n F ((1 : ℕ) : ℝ) (((derivative g).map wittVector_3).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : elimIdentity_128.CoeffSubmoduleCondition_2 p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) :=
        by
      simpa using wittVector_27 (K := K) (n := n) (x := F) elimIdentity_128.monotoneOneMul 0 (m + 1)
    simpa using lenInProof elimIdentity_128.monotoneOneMul (hcoefImpl F hF (m + 1)) h1
  have hWittVectorEqNatDegreeMapLe : (g.map (wittVector_3 (N := N))).natDegree ≤ N := natDegree_map_le.trans hCoeffLeN.le
  have hDLeN : ((derivative g).map (wittVector_3 (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [hCoeffLeN]; exact Nat.sub_le N 1))
  have hWittVector : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      elimIdentity_128.CoeffSubmoduleCondition_2 p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) →
        (∀ l, elimIdentity_128.CoeffSubmoduleCondition_2 p K n F ((1 : ℕ) : ℝ) (wittVector_3 (x l))) →
          elimIdentity_128.CoeffSubmoduleCondition_2 p K n F ((N + 1) * 1 : ℕ)
              (((derivative g).map wittVector_3).eval (WittVector.teichmuller p e)) :=
    fun F heImpl hF => evalInProof_3 elimIdentity_128.monotoneOneMul _ _ (hWittVector_3 F hF) heImpl hDLeN
  have hNatDegreeLeN : (((derivative g).map wittVector_3).eval (WittVector.teichmuller p e)).coeff 0 = d :=
      funext fun i => by
    rw [coeffEqProj, projEqEval]
    simp only [proj, WittVector.map_teichmuller, hd]
    exact evalIdentity_76 _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map wittVector_3).eval (WittVector.teichmuller p e) *
      WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, hNatDegreeLeN, WittVector.teichmuller_coeff_zero]
    funext i; exact (hMulIdentity_28 i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => wittVector_3 (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have hWittVectorEqGen : elimIdentity_128.CoeffSubmoduleCondition_2 p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) :=
      castOne elimIdentity_128.monotoneOneMul none
  have hGenIdentity_2 : ∀ l, elimIdentity_128.CoeffSubmoduleCondition_2 p K n F₁ ((1 : ℕ) : ℝ) (wittVector_3 (x l)) :=
      fun l => castOne elimIdentity_128.monotoneOneMul (some l)
  have hWittVectorEqGen_2 : elimIdentity_128.CoeffSubmoduleCondition_2 p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) :=
      castOne elimIdentity_128.monotoneOneMul none
  have hWittVectorEqGen_3 : elimIdentity_128.CoeffSubmoduleCondition_2 p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) :=
      castOne elimIdentity_128.monotoneOneMul (some none)
  have hWittVectorEqCastOne : ∀ l, elimIdentity_128.CoeffSubmoduleCondition_2 p K n F₂ ((1 : ℕ) : ℝ) (wittVector_3 (x l)) :=
      fun l => castOne elimIdentity_128.monotoneOneMul (some (some l))
  have hv₁ : elimIdentity_128.CoeffSubmoduleCondition_2 p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := wittVectorTeichmuller_2 (lenInProof elimIdentity_128.monotoneOneMul (hWittVector F₁ hWittVectorEqGen hGenIdentity_2) hWittVectorEqGen)
    rw [hΛ] at h
    exact gcongrInProof_2 elimIdentity_128.monotoneOneMul h (by omega)
  set submonoidInProof_6 := ((derivative g).map wittVector_3).eval
      (WittVector.teichmuller p e) * WittVector.teichmuller p u₀ with polynomialInProof_118
  have hI : elimIdentity_128.CoeffSubmoduleCondition_2 p K n F₂ ((N + 2 : ℕ) : ℝ) submonoidInProof_6 :=
    gcongrInProof_2 elimIdentity_128.monotoneOneMul (lenInProof elimIdentity_128.monotoneOneMul (hWittVector F₂ hWittVectorEqGen_3 hWittVectorEqCastOne)
        hWittVectorEqGen_2) (by omega)
  have hI0 : submonoidInProof_6.coeff 0 = fun i => (e i)⁻¹ := by
    rw [polynomialInProof_118, WittVector.mul_coeff_zero, hNatDegreeLeN, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, minimalPeriodInProof]
    rw [hMulIdentity_28 i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hd0Impl i), one_mul]
  set wittVectorCoeff_6 : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with hMatrixIdentity_4
  have hε0 : wittVectorCoeff_6.coeff 0 = e := by rw [hMatrixIdentity_4, WittVector.coeff_mk, he]
  have hDerivativeIdentity_5 : (((derivative g).map wittVector_3).eval wittVectorCoeff_6).coeff 0 = d := funext fun i => by
    rw [coeffEqProj, projEqEval, hMatrixIdentity_4, projIdentity_9, hd]
  have hInfinitePlace : elimIdentity_128.CoeffSubmoduleCondition_2 p K n F₂ c₂ wittVectorCoeff_6 := by
    refine hc₂ p K _ _ F₂ (g.map wittVector_3) wittVectorCoeff_6 (e * u₀) hWittVectorEqNatDegreeMapLe
      (fun m => gcongrInProof_2 elimIdentity_128.monotoneOneMul (hcoefImpl F₂ hWittVectorEqCastOne m) (by norm_num)) ?_ ?_ ?_ ?_
    · refine wIdentity_3 fun i => ?_
      rw [projEqEval, hMatrixIdentity_4, projIdentity_9, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, hDerivativeIdentity_5]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, minimalPeriodInProof]
      rw [hMulIdentity_28 i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (hd0Impl i)]
    · rw [hε0]; exact gcongrInProof_2 elimIdentity_128.monotoneOneMul hWittVectorEqGen_3 (by norm_num)
    · rw [map_mul]; exact gcongrInProof_2 elimIdentity_128.monotoneOneMul
          (lenInProof elimIdentity_128.monotoneOneMul hWittVectorEqGen_3 hWittVectorEqGen_2) (by norm_num)
  set subringZMod : ζ → WittVector p (Fin N → Ω) :=
      fun w => WittVector.mk p fun j i => (Z i w).coeff j with hZModEqSubgroup
  have hZ0 : ∀ w, (∑ j : Fin (M + 1), wittVector_3 (x (b w j)) * submonoidInProof_6 ^ (j : ℕ)).coeff 0 = (subringZMod w).coeff 0 :=
      fun w => by
    funext i
    rw [wittVectorEqCoeff_8, hI0]
    simp only [hZModEqSubgroup, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (hZImpl i w)
    simp only [map_mul, map_pow, map_sum, wittVectorEqCoeff_9] at hz
    exact sumEqZ _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, elimIdentity_128.CoeffSubmoduleCondition_2 p K n F₂ c₄ (subringZMod w) := fun w => by
    have hA : elimIdentity_128.CoeffSubmoduleCondition_2 p K n F₂ (M * c₂ : ℕ) (wittVectorCoeff_6 ^ M) := wittVectorSucc
        elimIdentity_128.monotoneOneMul hInfinitePlace M
    have hB : elimIdentity_128.CoeffSubmoduleCondition_2 p K n F₂ (1 + M * c₂ : ℕ)
        (-(∑ j : Fin (M + 1), wittVector_3 (x (b w j)) * wittVectorCoeff_6 ^ (M - j))) :=
      arithmeticFixedDegree_4 elimIdentity_128.monotoneOneMul (sumMembership_4 elimIdentity_128.monotoneOneMul _ _
          fun j _ => gcongrInProof_2 elimIdentity_128.monotoneOneMul
        (lenInProof elimIdentity_128.monotoneOneMul (hWittVectorEqCastOne _) (wittVectorSucc elimIdentity_128.monotoneOneMul hInfinitePlace (M -
            j)))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : elimIdentity_128.CoeffSubmoduleCondition_2 p K n F₂ (1 + M * (N + 2) : ℕ)
        (∑ j : Fin (M + 1), wittVector_3 (x (b w j)) * submonoidInProof_6 ^ (j : ℕ)) :=
      sumMembership_4 elimIdentity_128.monotoneOneMul _ _ fun j _ => gcongrInProof_2 elimIdentity_128.monotoneOneMul
        (lenInProof elimIdentity_128.monotoneOneMul (hWittVectorEqCastOne _) (wittVectorSucc elimIdentity_128.monotoneOneMul hI j))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _)
    refine hc₄ p K _ _ F₂ (C (wittVectorCoeff_6 ^ M) * X + C
        (-(∑ j : Fin (M + 1), wittVector_3 (x (b w j)) * wittVectorCoeff_6 ^ (M - j))))
      (subringZMod w) ((submonoidInProof_6 ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine arithmeticFixedDegree elimIdentity_128.monotoneOneMul ?_ ?_
      · split_ifs
        · exact gcongrInProof_2 elimIdentity_128.monotoneOneMul hA ((Nat.le_add_left _ 1).trans
            (Nat.le_add_right _ _))
        · exact wittVector_12 _
      · split_ifs
        · exact gcongrInProof_2 elimIdentity_128.monotoneOneMul hB (Nat.le_add_right _ _)
        · exact wittVector_12 _
    · refine wIdentity_3 fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, hMatrixIdentity_4, hZModEqSubgroup, projIdentity_9,
          projEqA]
      rw [hZImpl i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [coeffIdentity_31, coeffIdentity_31, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← hZ0 w]
      exact gcongrInProof_2 elimIdentity_128.monotoneOneMul (wittVectorTeichmuller_2 hΨ)
        (Nat.add_le_add_right (Nat.le_add_right 1 _) _)
    · exact gcongrInProof_2 elimIdentity_128.monotoneOneMul (wittVectorTeichmuller_2 (wittVectorSucc
        elimIdentity_128.monotoneOneMul hI M))
          (Nat.le_add_left _ _)
  have hSubringZModIdentity_2 : ev K (fun _ : ζ => n) subringZMod R = fun i => ev K _ (Z i) R := funext fun i => by
    change Pi.evalAlgHom K (fun _ => Ω) i (ev K _ subringZMod R) = ev K _ (Z i) R
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem :
      (fun i => ev K _ (Z i) R : Fin N → Ω) ∈ elimIdentity_128.submoduleInProof_17 p K n F₂
          ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := (elimIdentity_128.monotoneOneMul p K n _ _ F₂).2.2.2.2.2.2.2 ζ subringZMod c₄ k hZc
        (Submodule.mem_map_of_mem aevalCoeff_5)
    rw [AlgHom.toLinearMap_apply, hSubringZModIdentity_2] at h
    exact (elimIdentity_128.monotoneOneMul p K n _ _ F₂).1 (by push_cast; linarith) h
  have hclImpl := elimIdentity_128.submoduleMemMap p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2)
      (c₄ * k + 1) hn hvu hv₁ _ hmem
  have hCoeffIdentity_4 : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, wittVectorEqCoeff_9]
  have hfin := elimIdentity_128.sumMemSubmodule_6 x e hn hCoeffIdentity_4 hclImpl
  have key : ∑ i, (elimIdentity_128.derivativeEval ε i ^ (c₄ * k + 1)).coeff 0 ^ p ^ (n - 1) * ev K _ (Z i)
      R =
      ∑ i, (v ^ ((c₄ * k + 1) * p ^ (n - 1)) * fun i => ev K _ (Z i) R : Fin N → Ω) i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply, pow_mul, coeffIdentity_31, hvImpl]
  rw [key]
  exact hfin

end ExplicitBounds.NumberFieldAbc.GrowthSteps
