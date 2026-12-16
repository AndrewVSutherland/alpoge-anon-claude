module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_6
open MvPolynomial Arithmetic.V.EffectiveForm LogForms

variable (S : UltrafilterTendstoTendstoCharZero) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E
    Ω]

private theorem aevalIdentity_153 {ι L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L]
    (v : ι → L) (a : Fin (S.r + 1) ⊕ Fin (S.r + 1) → MvPolynomial ι S.E)
    (f : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :
    aeval v (aeval a f) = aeval (fun i => aeval v (a i)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [← IsScalarTower.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X]

theorem mvPolynomialGtAeval_3 {ι : Type} {ξ : ι → Ω} {y : ι → S.E} (hs : MvPolynomialAevalCondition_3 S.E ξ y) {P Q :
    S.G.Point Ω}
    {p q : S.G.Point S.E} {a b : Fin (S.r + 1) → MvPolynomial ι S.E} (hP : P.SrcCompatAevalIffTgtData fun l => aeval ξ (a
        l))
    (hQ : Q.SrcCompatAevalIffTgtData fun l => aeval ξ (b l)) (hp : p.SrcCompatAevalIffTgtData fun l => aeval y (a l)) (hq : q.SrcCompatAevalIffTgtData fun l =>
        aeval y (b l)) :
    ∃ c : Fin (S.r + 1) → MvPolynomial ι S.E,
      (P - Q).SrcCompatAevalIffTgtData (fun l => aeval ξ (c l)) ∧ (p - q).SrcCompatAevalIffTgtData fun l => aeval y (c l) := by
  obtain ⟨j, l₀, hj⟩ := S.G.complete S.E p q _ _ hp hq
  have logHeightLeFinrank : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (v : ι
      → L) l,
      aeval v (aeval (Sum.elim a b) (S.G.law j l)) =
        aeval (Sum.elim (fun l => aeval v (a l)) fun l => aeval v (b l)) (S.G.law j l) := by
    intro L _ _ _ _ v l
    rw [aevalIdentity_153]
    exact congrArg (fun w => aeval w (S.G.law j l)) (funext fun i => by rcases i with i | i <;> rfl)
  have hy0 : aeval y (aeval (Sum.elim a b) (S.G.law j l₀)) ≠ 0 := by rw [logHeightLeFinrank]; exact hj
  have hValueNeZero_17 : aeval ξ (aeval (Sum.elim a b) (S.G.law j l₀)) ≠ 0 := fun h => hy0 (hs _ h)
  refine ⟨fun l => aeval (Sum.elim a b) (S.G.law j l), ?_, ?_⟩
  · have h := S.G.sound Ω P Q _ _ hP hQ j l₀ (by rw [← logHeightLeFinrank]; exact hValueNeZero_17)
    simp only [← logHeightLeFinrank] at h
    exact h
  · have h := S.G.sound S.E p q _ _ hp hq j l₀ hj
    simp only [← logHeightLeFinrank] at h
    exact h

theorem mvPolynomialGtAeval_2 {ι : Type} {ξ : ι → Ω} {y : ι → S.E} (hs : MvPolynomialAevalCondition_3 S.E ξ y) {P :
    S.G.Point Ω}
    {p : S.G.Point S.E} {a : Fin (S.r + 1) → MvPolynomial ι S.E} (hP : P.SrcCompatAevalIffTgtData fun l => aeval ξ (a l))
    (hp : p.SrcCompatAevalIffTgtData fun l => aeval y (a l)) (n : ℕ) :
    ∃ c : Fin (S.r + 1) → MvPolynomial ι S.E,
      (n • P).SrcCompatAevalIffTgtData (fun l => aeval ξ (c l)) ∧ (n • p).SrcCompatAevalIffTgtData fun l => aeval y (c l) := by
  obtain ⟨z, hz, hz'⟩ := mvPolynomialGtAeval_3 S hs hP hP hp hp
  rw [sub_self] at hz hz'
  induction n with
  | zero => exact ⟨z, by simpa using hz, by simpa using hz'⟩
  | succ n ih =>
    obtain ⟨c, hc, hc'⟩ := ih
    obtain ⟨d, hd, hd'⟩ := mvPolynomialGtAeval_3 S hs hz hc hz' hc'
    obtain ⟨e, he, heImpl⟩ := mvPolynomialGtAeval_3 S hs hP hd hp hd'
    refine ⟨e, ?_, ?_⟩
    · rwa [zero_sub, sub_neg_eq_add, ← succ_nsmul'] at he
    · rwa [zero_sub, sub_neg_eq_add, ← succ_nsmul'] at heImpl

theorem algebraMapIdentity_190 {x : Fin (S.r + 1) → Ω} {o : Fin (S.r + 1)} (hx : (0 : S.G.Point
    Ω).SrcCompatAevalIffTgtData x)
    (ho : x o = 1) : ∃ e : Fin (S.r + 1) → S.E, ∀ l, algebraMap S.E Ω (e l) = x l := by
  obtain ⟨-, e, -, he⟩ := Point.existsPointSmul S.homogeneous (0 : S.G.Point S.E)
  have h0 : (0 : S.G.Point Ω).SrcCompatAevalIffTgtData fun l => algebraMap S.E Ω (e l) := by
    have h := S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) he
    rw [map_zero] at h
    exact h
  obtain ⟨u, hu, tendstoAtTop_26⟩ := hx.existsAlgebraMapRange h0
  have hIsOpenIdentity : algebraMap S.E Ω (e o) = u := by simpa [ho] using congrFun tendstoAtTop_26 o
  have hMulEqZero_10 : e o ≠ 0 := fun h => hu (by rw [← hIsOpenIdentity, h, map_zero])
  refine ⟨fun l => e l / e o, fun l => ?_⟩
  have hl : algebraMap S.E Ω (e l) = u * x l := by simpa using congrFun tendstoAtTop_26 l
  rw [map_div₀, hl, hIsOpenIdentity]
  field_simp

theorem valueEqZero_211 {η : S.G.Point Ω} (h : (0 : S.G.Point Ω).Specialises S.E η) : η = 0
    := by
  obtain ⟨o, x, hx, hPowBound_101⟩ := Point.existsPointSmul S.homogeneous η
  obtain ⟨-, c, -, rangeCondition_9⟩ := Point.existsPointSmul S.homogeneous (0 : S.G.Point Ω)
  have hc0 : c o ≠ 0 := Point.Specialises.lamNeZero h rangeCondition_9 hPowBound_101 (by rw [hx.2.1]; exact one_ne_zero)
  have hPointEqSmul : (0 : S.G.Point Ω).SrcCompatAevalIffTgtData ((c o)⁻¹ • c) := rangeCondition_9.smul (inv_ne_zero hc0)
  have hHomogeneous_12 : ((c o)⁻¹ • c) o = 1 := by simp [hc0]
  obtain ⟨e, he⟩ := algebraMapIdentity_190 S hPointEqSmul hHomogeneous_12
  have hspImpl := (Point.aevalEqZero_5 hPointEqSmul hPowBound_101 hHomogeneous_12 hx.2.1).1 h
  have hxe : x = (c o)⁻¹ • c := funext fun l => by
    have h1 := hspImpl (X l - C (e l)) (by simp [he])
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, he] at h1
    exact h1
  rw [hxe] at hPowBound_101
  exact hPowBound_101.ext hPointEqSmul

theorem pointMemSupportMatrix : (0 : S.G.Point S.E) ∈ S.supportMatrix (0 : S.G.Point Ω) := by
  have h := S.supportMatrixIdentity (Algebra.ofId S.E Ω) (0 : S.G.Point S.E)
  rw [map_zero] at h
  rw [h]
  exact fun _ _ _ h0 => h0

theorem isAlgebraicInProof_7 [CharZero Ω] {P : S.G.Point Ω} {o : Fin (S.r + 1)} {ξ : Fin
    (S.r + 1) → Ω}
    (hP : P.SrcCompatAevalIffTgtData ξ) (hIn : S.ω.AevalCondition o ξ) {n : ℕ} (hn : n ≠ 0) (hnPImpl : n • P = 0) (l : Fin (S.r +
        1)) :
    IsAlgebraic S.E (ξ l) := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  refine FiniteOfAlgebraicIndependentOreTheory.isAlgebraicInProof_4 fun D => ?_
  have hvalImpl : ∀ a, S.ω.value a o ξ (D.restrictScalars S.k) = 0 := by
    intro a
    have h2 : S.G.natDegreeIdentity S.homogeneous a (D.restrictScalars S.k) (n • P) =
        n • S.G.natDegreeIdentity S.homogeneous a (D.restrictScalars S.k) P := map_nsmul _ _ _
    rw [hnPImpl, map_zero] at h2
    rw [← S.G.evalIdentity_11 S.homogeneous a _ hP hIn]
    have h3 : (n : Ω) * S.G.natDegreeIdentity S.homogeneous a (D.restrictScalars S.k) P = 0 := by
      rw [← nsmul_eq_mul]; exact h2.symm
    exact (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 hn)
  exact S.spanning Ω o ξ hIn (D.restrictScalars S.k) hvalImpl l

end Corollaries.LogCotangent.GPointConditionCondition_6
