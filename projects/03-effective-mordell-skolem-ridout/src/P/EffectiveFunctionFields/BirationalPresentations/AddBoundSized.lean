module
public import P.EffectiveFunctionFields.BirationalPresentations.LiftCondition4

public section

noncomputable section
namespace Arithmetic.CurveReduction.EffectiveFormImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.EffectiveForm

private theorem boundedDegree_8 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P)
    (hg : g ≤ g') : Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem NormedAddCommGroupInnerProduct.sizedInProof_25 {ι : Type} [Fintype ι] [DecidableEq ι] {𝒟 : NormedAddCommGroupInnerProduct ι}
    {g g' : ℕ} (h : 𝒟.SizedImpl g) (hg : g ≤ g') : 𝒟.SizedImpl g' where
  card_le := h.card_le.trans hg
  bounded l := ⟨(h.bounded l).1.trans hg, fun k => boundedDegree_8 ((h.bounded l).2 k) hg⟩
  pos := h.pos
  boundedDegree_26 := boundedDegree_8 h.boundedDegree_26 hg
  hDvd_2 := h.hDvd_2
  hLeadDivisibility := h.hLeadDivisibility

private theorem addBound_679 {G : ℕ → ℕ} (hG : ValuationCondition G) (x : ℕ) : 11 * x + 2 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  rcases x with _ | x
  · norm_num
  · have h3 : 11 * (x + 1) + 2 ≤ (x + 1 + 2) ^ 3 := by
      ring_nf
      nlinarith [Nat.zero_le (x ^ 3), Nat.zero_le (x ^ 2)]
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem bBound_4 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem powBoundInProof_132 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) h
  rw [Function.iterate_succ_apply']
  exact bBound_4 hG _

private theorem addBound_458 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 9 * G g + 2 ≤ G' g :=
  calc 9 * G g + 2 ≤ 11 * G g + 2 := by omega
    _ ≤ G^[2] g := addBound_679 hL.1          _
    _ ≤ G^[99] g := powBoundInProof_132 hL.1         (by norm_num) g
    _ ≤ G' g := hL.2 g

private theorem addBound_292 {G G' : ℕ → ℕ} (hL : Lift G G') (g a : ℕ) :
    G ((g + 1) * (a + 1)) + (G ((g + 1) * (a + 1)) + (9 * G g + 2)) ≤ G' (g + a) := by
  have hg : G g ≤ G ((g + 1) * (a + 1)) := hL.1.1 (by nlinarith)
  have h1 : (g + 1) * (a + 1) ≤ G (g + a) :=
    calc (g + 1) * (a + 1) ≤ (g + a + 2) ^ 2 := by nlinarith
      _ ≤ (g + a + 2) ^ (g + a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (g + a) := hL.1.2 _
  calc _ ≤ 11 * G ((g + 1) * (a + 1)) + 2 := by omega
    _ ≤ G (G ((g + 1) * (a + 1))) := addBound_679     hL.1 _
    _ ≤ G^[3] (g + a) := hL.1.1 (hL.1.1 h1)
    _ ≤ G^[99] (g + a) := powBoundInProof_132 hL.1           (by norm_num) _
    _ ≤ G' (g + a) := hL.2 _

private theorem submoduleDepBound_19 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {κ : Type}
    {dep : κ → ℕ} {ω : κ → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : submoduleDep p dep K ω γ ≤ submoduleDep p dep K ω γ' :=
  fun _ hQ => (depIffSupport (p := p)).2 fun a ha => ((depIffSupport (p := p)).1 hQ a ha).trans h

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type}

private theorem powIdentity_506 (hC : PrimeCharPCondition_42) (f : MvPolynomial ι ℤ) (n : ℕ) :
    mvPolynomialSubfield p K (f ^ n) = mvPolynomialSubfield p K f ^ n := by
  rw [(hC p K ι (f ^ n)).2.1, (hC p K ι f).2.1, map_pow, map_pow]

private theorem subfieldEqAeval_4 (hC : PrimeCharPCondition_42) (x : Pt p ι K) (f : MvPolynomial ι ℤ) :
    ev K _ x (mvPolynomialSubfield p K f) = (aeval x f).coeff 0 ^ p := by
  rw [mvPolynomialSubfield, map_pow, (hC p K ι f).2.2 K x 0 two_pos]

private theorem submoduleDepMembership_22 (hC : PrimeCharPCondition_42) (u : ι) :
    mvPolynomialSubfield p K (X u) ∈ submoduleDep p (fun _ : ι => 2) K 1 1 := by
  have h0 := ((hC p K ι (X u)).1 1 1 1 (totalDegree_X u).le zero_le_one fun _ => le_rfl).1
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simpa [mvPolynomialSubfield, hp] using powMemDep h0 p

theorem addBoundSized : ArithmeticAllDegreesFormCondition_13 := by
  intro hC hRS G G' hL hNS hN ι _ _ 𝒟 g hg
  obtain ⟨hS, hrel, hjacImpl, -⟩ := hNS ι 𝒟 g hg
  refine ⟨9 * G g + 2, addBound_458 hL g, fun a => ?_⟩
  obtain ⟨e, he, hNF⟩ := hN ι 𝒟 ((g + 1) * (a + 1)) (NormedAddCommGroupInnerProduct.sizedInProof_25 hg (by nlinarith))
  refine ⟨e, G ((g + 1) * (a + 1)) + (9 * G g + 2),
    (Nat.add_le_add_right he _).trans (addBound_292 hL g a),
    fun p _ K _ _ _ hp u τ t₀ γ P R x₀ hτ hPMemSubmoduleDep hP hR hV hx₀ hNeInProof => ?_⟩
  have hRangeRel : ∀ x : Pt p ι K, AevalConditionAevalCondition (Set.range 𝒟.rel) 𝒟.E x →
      AevalConditionAevalCondition (Set.range 𝒟.rel) 𝒟.arithmeticEqMvPolynomial x := by
    rintro x ⟨hx, hxE⟩
    obtain ⟨q, hq⟩ := hg.hDvd_2
    refine ⟨hx, fun h0 => hxE ?_⟩
    rw [hq, map_mul, WittVector.mul_coeff_zero, h0, zero_mul]
  have hx₁ := hRangeRel x₀ hx₀
  have hMapZeroDistinct_2 : (wittVector_20 p K 𝒟.arithmeticEqMvPolynomial).coeff 0 ≠ 0 := fun h => hx₁.2 (by
    rw [← (hC p K ι 𝒟.arithmeticEqMvPolynomial).2.2 K x₀ 0 two_pos, h, map_zero])
  obtain ⟨𝒯, hT⟩ := hRS ι _ 𝒟.rel 𝒟.arithmeticEqMvPolynomial (G g) hS (fun l => (hrel l).1) hjacImpl.1 p K hp hMapZeroDistinct_2
  have hagImpl : ((a * g : ℕ) : ℝ) ≤ G ((g + 1) * (a + 1)) := by
    exact_mod_cast (by nlinarith : a * g ≤ (g + 1) * (a + 1)).trans (bBound_4 hL.1 _)
  have hdegImpl : ∀ Q ∈ submoduleDep p (fun _ : ι => 2) K 1 g,
      𝒯 (Q ^ a) ∈ submoduleDep p _ K 1 ((G ((g + 1) * (a + 1)) + (9 * G g + 2) : ℕ) : ℝ) := by
    intro Q hQ
    refine submoduleDepBound_19 p K ?_
      (hT.degree 1 1 _ zero_le_one (fun _ => by simp) _ (powMemDep hQ a))
    push_cast at hagImpl ⊢
    linarith
  have hu := submoduleDepMembership_22 p K hC u
  have hA : P ^ a - mvPolynomialSubfield p K (X u) ^ a * R ^ a ∈
      submoduleDep p (fun _ : ι => 2) K 1 ((g + 1) * (a + 1) : ℕ) := by
    refine Submodule.sub_mem _ (submoduleDepBound_19 p K ?_ (powMemDep hP a))
      (submoduleDepBound_19 p K ?_ (mulMemDep (powMemDep hu a) (powMemDep hR a)))
    · push_cast
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    · push_cast
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hkill := hT.null _ _ (hNF p K _ hA fun x hx => by
    rw [map_sub, map_mul, map_pow, map_pow, map_pow, subfieldEqAeval_4 p K hC, aeval_X, hV x hx, mul_pow,
      sub_self])
  have key : 𝒯 (mvPolynomialSubfield p K 𝒟.E ^ e * (P ^ a - mvPolynomialSubfield p K (X u) ^ a * R ^ a)) =
      mvPolynomialSubfield p K 𝒟.E ^ e * (𝒯 (P ^ a) - mvPolynomialSubfield p K (X u) ^ a * 𝒯 (R ^ a)) := by
    rw [← powIdentity_506 p K hC 𝒟.E e, hT.hMulIdentity_7, map_sub, ← powIdentity_506 p K hC (X u) a, hT.hMulIdentity_7]
  refine ⟨𝒯 (P ^ a), 𝒯 (R ^ a), hT.degree τ t₀ _ ((hτ u).1.trans (hτ u).2) hτ _ (powMemDep hPMemSubmoduleDep a),
    hdegImpl P hP, hdegImpl R hR, key ▸ hkill, ?_⟩
  rw [hT.value x₀ hx₁, map_pow]
  exact mul_ne_zero (pow_ne_zero _ hx₁.2) (pow_ne_zero _ hNeInProof)

end Arithmetic.CurveReduction.EffectiveFormImpl
