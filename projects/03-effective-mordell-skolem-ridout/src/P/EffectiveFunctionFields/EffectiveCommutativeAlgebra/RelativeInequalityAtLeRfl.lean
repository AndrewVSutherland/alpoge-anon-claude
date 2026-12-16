module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.Model
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm Fintype
open scoped Nat Matrix

private theorem boundedDegree_15 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

private theorem boundedDegreeMvPolynomial_34 {σ : Type} {g : ℕ} : Bounded g (0 : MvPolynomial σ ℤ) := by
  obtain ⟨-, h, -⟩ := boundedDegree_2 σ σ g g 0 0
  exact h

private theorem mulEqK_2 {q : ℚ} {n : ℕ} (h : q.den ∣ n) : ∃ k : ℤ, (n : ℚ) * q = k := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t * q.num, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

private theorem rangeMembership_52 {σ : Type} (p : MvPolynomial σ ℚ) {n : ℕ} (h : ∀ c ∈ p.coeffs, c.den ∣ n) :
    n • p ∈ Set.range (map (Int.castRingHom ℚ)) := by
  rw [mem_range_map_iff_coeffs_subset]
  intro c hc
  obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
  rw [coeff_smul, nsmul_eq_mul]
  by_cases hm : p.coeff m = 0
  · exact ⟨0, by simp [hm]⟩
  · obtain ⟨k, hk⟩ := mulEqK_2 (h _ (coeff_mem_coeffs m hm))
    exact ⟨k, by simp [hk]⟩

private theorem dNeMvPolynomial_2 {σ κ : Type} [Finite κ] (z : κ → MvPolynomial σ ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ z' : κ → MvPolynomial σ ℤ, ∀ j, mvPolynomialInProof_39 ℚ (z' j) = n • z j := by
  classical
  have := Fintype.ofFinite κ
  set n := ∏ j, ∏ c ∈ (z j).coeffs, c.den
  refine ⟨n, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun c _ => c.den_ne_zero
  · have h : ∀ j, n • z j ∈ Set.range (map (Int.castRingHom ℚ)) := fun j =>
      rangeMembership_52 _ fun c hc =>
        (Finset.dvd_prod_of_mem _ hc).trans (Finset.dvd_prod_of_mem (fun j => ∏ c ∈ (z j).coeffs, c.den)
          (Finset.mem_univ j))
    exact ⟨fun j => (h j).choose, fun j => (h j).choose_spec⟩

theorem mvPolynomialEqPow_16 {σ μ κ : Type} [Fintype κ] {m : ℕ} (A : Matrix μ κ (MvPolynomial σ ℤ))
    (B : Matrix κ (Fin m) (MvPolynomial σ ℤ)) (N : ℕ)
    (hB : ∀ x, A.map (mvPolynomialInProof_39 ℚ) *ᵥ x = 0 → ∃ z, B.map (mvPolynomialInProof_39 ℚ) *ᵥ z = x)
    (hT : ∀ (n : ℕ) (b : κ → MvPolynomial σ ℤ), n ≠ 0 → (∃ x, B *ᵥ x = n • b) →
      ∃ (a : ℕ) (x : Fin m → MvPolynomial σ ℤ), B *ᵥ x = N ^ a • b)
    (x : κ → MvPolynomial σ ℤ) (hx : A *ᵥ x = 0) :
    ∃ (a : ℕ) (z : Fin m → MvPolynomial σ ℤ), B *ᵥ z = N ^ a • x := by
  have h1 : A.map (mvPolynomialInProof_39 ℚ) *ᵥ (mvPolynomialInProof_39 ℚ ∘ x) = 0 := funext fun i => by
    rw [← RingHom.map_mulVec, hx, Pi.zero_apply, map_zero, Pi.zero_apply]
  obtain ⟨z, hz⟩ := hB _ h1
  obtain ⟨n, hn, z', hz'⟩ := dNeMvPolynomial_2 z
  refine hT n x hn ⟨z', funext fun i => MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_⟩
  have h2 : mvPolynomialInProof_39 ℚ ∘ z' = n • z := funext hz'
  change mvPolynomialInProof_39 ℚ ((B *ᵥ z') i) = mvPolynomialInProof_39 ℚ ((n • x) i)
  rw [RingHom.map_mulVec, h2, Matrix.mulVec_smul, hz, Pi.smul_apply, Pi.smul_apply, map_nsmul]
  rfl

namespace ModelInProof
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : ModelInProof g w) [Fintype ι] [DecidableEq ι]

theorem mapNsmulSmulMulAssocGt (n : ℕ) (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.powerSeriesExpand (fun β => n • a β) = n • M.powerSeriesExpand a := by
  simp only [powerSeriesExpand, map_nsmul, smul_mul_assoc, Finset.smul_sum]

end ModelInProof

private theorem existsCardEquivFin {R α : Type} [Zero R] [Fintype α] (h : α → R) {n : ℕ} (hn : card α ≤ n) :
    ∃ f : Fin n → R, (∀ k, f k = 0 ∨ ∃ a, f k = h a) ∧ ∀ a, ∃ k, f k = h a := by
  classical
  refine ⟨fun k => if hk : (k : ℕ) < card α then h ((equivFin α).symm ⟨k, hk⟩) else 0, fun k => ?_, fun a => ?_⟩
  · dsimp only
    split_ifs with hk
    exacts [Or.inr ⟨_, rfl⟩, Or.inl rfl]
  · refine ⟨⟨equivFin α a, (equivFin α a).2.trans_le hn⟩, ?_⟩
    simp

section CoeffCondition
variable {G : ℕ → ℕ} (h : ValuationCondition G) {i j b x y : ℕ}
include h

private theorem addLeMax_8 (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  h.add_memInProof (h.up hx (le_max_left _ _)) (h.up hy (le_max_right _ _))

private theorem mulLeMax_6 (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  h.mulLeMax (h.up hx (le_max_left _ _)) (h.up hy (le_max_right _ _))

private theorem powLeMax_14 (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  h.derivIdealSheafIterate_pow_le (h.up hx (le_max_left _ _)) (h.up hy (le_max_right _ _))

end CoeffCondition

theorem relativeInequalityAtLeRfl : LiftEtaleCoordinatesCondition_5 := by
  intro G G' hL hgateInProof coeApply E g ι _ w hw
  classical
  obtain ⟨hLead_2, htraceInProof, -⟩ := hgateInProof
  have hG := hL.1
  obtain ⟨M⟩ := coeApply E g ι w hw
  have RelativeInequalityAt : G g ≤ G^[1] g := le_rfl
  have castInProof_2 : card ι ≤ G^[1] g := hw.2.1.trans (hG.valuationStrictBound_2 g).le
  have A1 : 1 ≤ G^[1] g := by have := hG.addBound_4 g; simp only [Function.iterate_one]; omega
  have A2 : 2 ≤ G^[1] g := by have := hG.addBound_4 g; simp only [Function.iterate_one]; omega
  have hupImpl : ∀ {x : ℕ}, x ≤ G^[99] g → x ≤ G' g := fun hx => hx.trans (hL.2 g)
  have hS : factorialInProof_20 (G g) (card ι) ≤ G^[30] g := by
    have tt := addLeMax_8 hG (mulLeMax_6 hG A2 RelativeInequalityAt) A1
    exact hG.up (addLeMax_8 hG (addLeMax_8 hG (addLeMax_8 hG RelativeInequalityAt (addLeMax_8 hG (addLeMax_8 hG (mulLeMax_6 hG
      (mulLeMax_6 hG castInProof_2 RelativeInequalityAt) RelativeInequalityAt) RelativeInequalityAt) A1)) (addLeMax_8 hG (powLeMax_14 hG (addLeMax_8 hG RelativeInequalityAt A1) castInProof_2)
      (addLeMax_8 hG (mulLeMax_6 hG (mulLeMax_6 hG castInProof_2 RelativeInequalityAt) RelativeInequalityAt) A1))) (addLeMax_8 hG RelativeInequalityAt (addLeMax_8 hG
      (mulLeMax_6 hG (mulLeMax_6 hG castInProof_2 RelativeInequalityAt) tt) (mulLeMax_6 hG castInProof_2 (mulLeMax_6 hG RelativeInequalityAt (addLeMax_8 hG tt tt))))))
      (by norm_num)
  set g1 := factorialInProof_20 (G g) (card ι)
  have hB1 : G g1 ≤ G^[31] g := hG.powBoundInProof_4 hS
  have hB2 : G (G g1) ≤ G^[32] g := hG.powBoundInProof_4 hB1
  obtain ⟨m, B, hBs, hAB, hDimMatrixCard⟩ := hLead_2 g1 (Fin M.dim) _ _ M.matrixCard M.factorialCard
  have hT := htraceInProof (G g1) _ _ _ B hBs
  have hkerImpl := mvPolynomialEqPow_16 M.matrixCard B (G (G g1))! (fun x hx => hDimMatrixCard ℚ trivial
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)).isUnit x hx) hT
  have hcol : ∀ j, M.matrixCard *ᵥ (fun r => B r j) = 0 := fun j => funext fun i => by
    have := congrFun (congrFun hAB i) j
    rw [Matrix.mul_apply] at this
    exact this
  let rangeEqTop : ι ⊕ Fin m → MvPolynomial ι ℤ := Sum.elim M.mvPolynomialInProof_550 fun j => M.powerSeriesExpand fun β => B (.inl β) j
  have hm : m ≤ G g1 := by have := hBs.1; simp only [Fintype.card_fin] at this; omega
  have hcountImpl : card (ι ⊕ Fin m) ≤ G' g := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact hupImpl (hG.up (addLeMax_8 hG castInProof_2 (hB1.trans' hm)) (by norm_num))
  obtain ⟨f, rEqZero, hf1⟩ := existsCardEquivFin rangeEqTop hcountImpl
  have submoduleSpanInProof_54 : ∀ a, rangeEqTop a ∈ Ideal.span (Set.range f) := fun a => by
    obtain ⟨k, hk⟩ := hf1 a
    exact Ideal.subset_span ⟨k, hk⟩
  refine ⟨f, fun k => ?_, fun F hF => ?_⟩
  · rcases rEqZero k with h | ⟨a, h⟩
    · rw [h]
      exact ⟨zero_mem _, boundedDegreeMvPolynomial_34⟩
    · rw [h]
      rcases a with l | j
      · refine ⟨M.mvPolynomialMembership_40 l, boundedDegree_15 (hupImpl ?_) (M.boundedDegreeMvPolynomial_48 l)⟩
        exact hG.up (addLeMax_8 hG (addLeMax_8 hG (addLeMax_8 hG RelativeInequalityAt (mulLeMax_6 hG RelativeInequalityAt RelativeInequalityAt))
          (mulLeMax_6 hG RelativeInequalityAt (addLeMax_8 hG RelativeInequalityAt A1))) (addLeMax_8 hG RelativeInequalityAt A1)) (by norm_num)
      · change M.powerSeriesExpand (fun β => B (.inl β) j) ∈ evalEqZero_4 w ∧
          Bounded (G' g) (M.powerSeriesExpand fun β => B (.inl β) j)
        refine ⟨M.inlMembership_6 (fun r => B r j) (hcol j), boundedDegree_15 (hupImpl ?_)
          (M.boundedDegreeCard_13 (b := G g1) _ fun β => hBs.2 _ _)⟩
        exact hG.up (addLeMax_8 hG (addLeMax_8 hG (addLeMax_8 hG hB1 (mulLeMax_6 hG hB1 RelativeInequalityAt))
          (mulLeMax_6 hG castInProof_2 (mulLeMax_6 hG RelativeInequalityAt (addLeMax_8 hG RelativeInequalityAt A1)))) (powLeMax_14 hG (addLeMax_8 hG RelativeInequalityAt A1) castInProof_2))
          (by norm_num)
  ·
    obtain ⟨k, a, hk⟩ := M.mvPolynomialMemIdeal_6 F
    have hJImpl : Ideal.span (Set.range M.mvPolynomialInProof_550) ≤ Ideal.span (Set.range f) :=
      Ideal.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact submoduleSpanInProof_54 (.inl l))
    have hJ' : Ideal.span (Set.range M.mvPolynomialInProof_550) ≤ evalEqZero_4 w :=
      Ideal.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact M.mvPolynomialMembership_40 l)
    have ha : M.powerSeriesExpand a ∈ evalEqZero_4 w := by
      have := Ideal.sub_mem _ (Ideal.mul_mem_left _ ((M.lead : MvPolynomial ι ℤ) ^ k) hF) (hJ' hk)
      rwa [sub_sub_cancel] at this
    obtain ⟨s, hs⟩ := M.mvPolynomialEqZero_58 a ha
    obtain ⟨e, z, hz⟩ := hkerImpl _ hs
    set N := (G (G g1))!
    have hexpImpl : (N ^ e) • M.powerSeriesExpand a ∈ Ideal.span (Set.range f) := by
      have h1 : M.powerSeriesExpand (fun β => ∑ j, B (.inl β) j * z j) = (N ^ e) • M.powerSeriesExpand a := by
        rw [← M.mapNsmulSmulMulAssocGt]
        congr 1
        funext β
        have := congrFun hz (.inl β)
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Sum.elim_inl] at this
        exact this
      rw [← h1, M.sumEqAeval]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (submoduleSpanInProof_54 (.inr j))
    have hF' : (N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F) ∈ Ideal.span (Set.range f) := by
      have : (N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F) =
          (N ^ e) • M.powerSeriesExpand a + (N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F - M.powerSeriesExpand a) := by
        rw [← smul_add, add_sub_cancel]
      rw [this]
      refine add_mem hexpImpl ?_
      rw [nsmul_eq_mul]
      exact Ideal.mul_mem_left _ _ (hJImpl hk)
    obtain ⟨r1, hr1⟩ := Nat.factorial_dvd_factorial (hupImpl (hG.up hB2 (by norm_num)))
    have hlead : M.lead ≤ G' g := hupImpl (hG.up (M.size.2.1.trans RelativeInequalityAt) (by norm_num))
    obtain ⟨r2, hr2Impl⟩ := Nat.dvd_factorial M.hLeadPos hlead
    refine ⟨e + k, ?_⟩
    have key : (G' g)! ^ (e + k) • F =
        ((r1 ^ e * r2 ^ k : ℕ) : MvPolynomial ι ℤ) * ((N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F)) := by
      have E1Impl : (G' g)! ^ e = (N * r1) ^ e := by rw [← hr1]
      have E2 : (G' g)! ^ k = (M.lead * r2) ^ k := by rw [← hr2Impl]
      rw [pow_add, E1Impl, E2, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    rw [key]
    exact Ideal.mul_mem_left _ _ hF'

end Arithmetic.EffectiveAlgebra
