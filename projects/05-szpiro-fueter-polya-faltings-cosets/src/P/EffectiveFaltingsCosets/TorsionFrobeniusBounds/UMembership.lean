module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgebraicIndependentIff
import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PointConditionGCondition
open MvPolynomial Arithmetic.V.EffectiveForm

variable (S : UltrafilterTendstoTendstoCharZero)

private theorem constEqC_2 (c : S.G.Point S.E) : S.const S.E c = c :=
  (S.G.pointGtHIdentityGt S.homogeneous _ (LogForms.Point.repInProof c)).ext
    (by simpa using LogForms.Point.repInProof c)

private def mvPolynomialInProof_972 (j : Fin S.G.n) (c : Fin (S.r + 1) → S.E) (l : Fin (S.r + 1)) :
    MvPolynomial (Fin (S.r + 1)) S.E :=
  aeval (Sum.elim X fun i => C (c i)) (S.G.law j l)

private theorem aevalIdentity_719 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L]
    (j : Fin S.G.n) (c : Fin (S.r + 1) → S.E) (l : Fin (S.r + 1)) (v : Fin (S.r + 1) → L) :
    aeval v (mvPolynomialInProof_972 S j c l) = aeval (Sum.elim v fun i => algebraMap S.E L (c i)) (S.G.law j l) := by
  change ((aeval v).restrictScalars S.k) (mvPolynomialInProof_972 S j c l) = _
  rw [mvPolynomialInProof_972, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext s
  cases s <;> simp

theorem uMembership_13 {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : BallEtaleSizedIteratesData G) (hLogBound_47 : PointCondition_3 G)
    {g m : ℕ} {θ : S.k} (hS : S.GenCardCondition g θ) (hgm : g ≤ m) {Ω : Type} [Field Ω] [CharZero Ω]
        [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.Point Ω} {o : Fin (S.r + 1)} {ξ : Fin
        (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.AlgebraicIndependentAlgOfSize_2 g P o ξ T) {x : S.G.Point S.E} {w : Fin
        (S.r + 1) → S.E}
    (hx : x.SrcCompatAevalIffTgtData w) (hgen : CharZeroIntermediateFieldCondition (G^[6] m) ξ T w) {u : S.G.Point S.E} {c : Fin (S.r + 1) → S.E}
        (hu : u.SrcCompatAevalIffTgtData c)
    (hc : ∀ l, Exceptional m fun _ : Unit => c l)
        (hxu : x + u ∈ S.supportMatrix P) : u ∈ S.addSubgroupPoint P := by
  classical
  have hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G := hT.1.2.1
  have hr : S.r + 1 ≤ g := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1
  have hyT : AlgebraicIndependent ℚ fun t : T => ξ t :=
    (S.algebraicIndependentIff _).1 hP.2.2.1
  set c' := (-u).1.rep
  have hPointIdentity_7 : (-u).SrcCompatAevalIffTgtData c' := LogForms.Point.repInProof _
  obtain ⟨j, l₀, hj⟩ := S.G.complete S.E x (-u) w c' hx hPointIdentity_7
  have hj' : aeval w (mvPolynomialInProof_972 S j c' l₀) ≠ 0 := by
    rw [aevalIdentity_719]
    simpa using hj
  have hIsUnitEqHxu : (x + u).SrcCompatAevalIffTgtData fun l => aeval w (mvPolynomialInProof_972 S j c' l) := by
    have h : (x - -u).SrcCompatAevalIffTgtData fun l => aeval (Sum.elim w c') (S.G.law j l) :=
      S.G.sound S.E x (-u) w c' hx hPointIdentity_7 j l₀ hj
    rw [sub_neg_eq_add] at h
    convert h using 2 with l
    rw [aevalIdentity_719]
    simp
  have hAevalNeHj : aeval ξ (mvPolynomialInProof_972 S j c' l₀) ≠ 0 := fun h0 => hj' (hgen.1 _ h0)
  have hAlgebraMapNeMapZero_3 : (S.const Ω (-u)).SrcCompatAevalIffTgtData fun l => algebraMap S.E Ω (c' l) :=
    S.G.pointGtHIdentityGt S.homogeneous _ hPointIdentity_7
  have hη : (P + S.const Ω u).SrcCompatAevalIffTgtData fun l => aeval ξ (mvPolynomialInProof_972 S j c' l) := by
    have hNeInProof : aeval (Sum.elim ξ fun l => algebraMap S.E Ω (c' l)) (S.G.law j l₀) ≠ 0 := by
      rwa [← aevalIdentity_719]
    have h : (P - S.const Ω (-u)).SrcCompatAevalIffTgtData fun l =>
        aeval (Sum.elim ξ fun l => algebraMap S.E Ω (c' l)) (S.G.law j l) :=
      S.G.sound Ω P _ ξ _ hP.2.1 hAlgebraMapNeMapZero_3 j l₀ hNeInProof
    rw [map_neg, sub_neg_eq_add] at h
    convert h using 2 with l
    exact aevalIdentity_719 S j c' l ξ
  have hcs : ∀ l, AlgOfSize m (fun t : T => ξ t) (algebraMap S.E Ω (c l)) := by
    intro l
    obtain ⟨H, hH, hb, hz⟩ := hc l
    refine ⟨rename (fun _ : Unit => (none : Option T)) H, fun h => hH ?_, hb.rename _, ?_⟩
    · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
    · rw [aeval_rename]
      have : ((fun o : Option T => o.elim (algebraMap S.E Ω (c l)) fun t : T => ξ t) ∘
          fun _ : Unit => (none : Option T)) = algebraMap S.E Ω ∘ fun _ => c l := rfl
      rw [this, aeval_algebraMap_apply, hz, map_zero]
  have hConstEqHomogeneous : (S.const Ω u).SrcCompatAevalIffTgtData fun l => algebraMap S.E Ω (c l) := S.G.pointGtHIdentityGt S.homogeneous _ hu
  obtain ⟨-, b, -, hb, hbs⟩ := UltrafilterTendstoTendstoCharZero.existsAevalConditionAlgOfSize_2 S hR hG (hS.mono hgm) hyT hP.2.1 hConstEqHomogeneous
    (fun l => (hP.2.2.2 l).mono hgm) hcs
  have hr' : S.r + 1 ≤ G^[3] m := hr.trans (hgm.trans (hG.bLePow 3 m))
  have hle : G (G^[3] m) ≤ G^[6] m := by
    rw [← Function.iterate_succ_apply' G 3 m]
    exact hG.powLeSize (by norm_num) le_rfl
  have hSqrtEqMulLeMulOfNonnegLeft : P.Specialises S.E (P + S.const Ω u) :=
    hLogBound_47 S (G^[3] m) Ω Ω P o ξ T hr' (hP.mono (hgm.trans (hG.bLePow 3 m))) (Fin (S.r + 1)) ξ T w
      (by simpa using hr') hP.2.2.1 (hgen.mono hle) (P + S.const Ω u) (x + u)
      (fun l => mvPolynomialInProof_972 S j c' l) b hη hIsUnitEqHxu hb hbs hxu
  rw [S.supportMatrixIff]
  intro p hp
  have h := UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory.constSpecialises S hp u
  rw [constEqC_2] at h
  exact LogForms.Point.Specialises.trans hSqrtEqMulLeMulOfNonnegLeft h

end Corollaries.LogCotangent.PointConditionGCondition
