module

public import P.Framework.PointHyperplaneModels.ModelConstruction.FinSrc

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingSrcTheory
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open PointHyperplaneModel
theorem iEqJ_10 {G : Type} [Group G] {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action G M} {b : Action G N}
    {i j : SubAppZModLeComapData a b}
    (h : ∀ ι [Fintype ι] A, i.hom.app ι A = j.hom.app ι A) : i = j := by
  obtain ⟨⟨f, _, _⟩, _, _⟩ := i
  obtain ⟨⟨g, _, _⟩, _, _⟩ := j
  obtain rfl : @f = @g := by
    funext ι _
    exact BoundedLatticeHom.ext (h ι)
  rfl
theorem denseRangeGe (m : Measure ℝ) [IsFiniteMeasure m] :
    ∃ l : ℕ → ℝ≥0, DenseRange l ∧ ∀ n, LogbPrimePrimeCondition p m (l n) := by
  obtain ⟨t, htsImpl, htc, htd⟩ := (dense_biInter_of_isOpen (fun _ _ => isOpen_compl_singleton)
    (countableGe (p := p) m) fun x _ => dense_compl_singleton x).exists_countable_dense_subset
  obtain ⟨l, rfl⟩ := htc.exists_eq_range htd.nonempty
  exact ⟨l, htd, fun n => not_not.1 fun h => Set.mem_iInter₂.1 (htsImpl ⟨n, rfl⟩) _ h rfl⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem sqEqSqValueNonneg {σ : SubringGenEvalCanData K p} {Y P γ δ} (hY : σ.SrcCompatAevalIffTgtData Y γ) (hP : σ.SrcCompatAevalIffTgtData P δ) (hc : Compatible Y P)
    (hu : P.IsStarExtremal) (h : ExpSymCondition (σ.B.ofWeight γ) (σ.B.ofWeight δ)) : ExpSymCondition Y P := by
  have e := hY.aevalIff_3.topBoxCondition hP.aevalIff_3 hc
  have n : ∀ {Z γ}, σ.SrcCompatAevalIffTgtData Z γ → radius ((σ.B.ofWeight γ).f 0) ^ 2 = radius (Z.f 0) ^ 2 := fun h =>
    (matrixEqPow _).symm.trans ((h.aevalIff_3.topBoxCondition h.aevalIff_3 (topConstSmul _)).2.trans (matrixEqPow _))
  have hS : Y.S = (σ.B.ofWeight γ).S := (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1
    ((σ.powIdentity_51 hY).trans (σ.B.powIdentity_49 σ.S.tgt.one γ).symm)
  refine ⟨hc, hu, hS.trans (h.eq.trans ((pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_))⟩
  rw [← completionIdentity, ← completionIdentity, completionIdentityEqPow hc, completionIdentityEqPow e.1, e.2, n hY, n hP]
structure Over (σ τ : SubringGenEvalCanData K p) (E : Ext σ.S τ.S) : Prop where
  X : τ.X = σ.X.topNullCondition E.i
  coneAckMembershipNe : ∀ γ, τ.B.ofWeight γ = (σ.B.ofWeight γ).topNullCondition E.i'
theorem overPush (σ : SubringGenEvalCanData K p) {T} (E : Ext σ.S T) : Over σ (σ.push E) E :=
  ⟨rfl, σ.B.evalIdentityFinrankBoundEq σ.S.tgt.one E.i'⟩
omit [IsAlgClosed K] in
theorem Over.hasImpl {σ τ : SubringGenEvalCanData K p} {E : Ext σ.S τ.S} (h : Over σ τ E) {Y γ} (hY : σ.SrcCompatAevalIffTgtData Y γ) :
    τ.SrcCompatAevalIffTgtData (Y.topNullCondition E.i) γ :=
  ⟨by rw [h.X]; exact (iffSetoidMatrix E.i).2 hY.compat, by rw [h.coneAckMembershipNe]; exact E.nullCondition hY.aevalIff_3⟩
theorem extIdentity (s : ℕ → SubringGenEvalCanData K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S)
    (h : ∀ n, Over (s n) (s (n + 1)) (E n)) :
    ∃ (Ω : SubringGenEvalCanData K p) (L : ∀ n, Ext (s n).S Ω.S), (∀ n, Over (s n) Ω (L n)) ∧
      ∀ n (Y : PointHyperplaneModel (s n).S.src.a), (Y.topNullCondition (E n).i).topNullCondition (L (n + 1)).i = Y.topNullCondition (L n).i := by
  obtain ⟨T, L, hL⟩ := extEqApp (fun n => (s n).S) E
  have k n : (E n).i.trans (L (n + 1)).i = (L n).i ∧ (E n).i'.trans (L (n + 1)).i' = (L n).i' :=
    ⟨iEqJ_10 (hL n).1, iEqJ_10 (hL n).2⟩
  have hX n : (s n).X.topNullCondition (L n).i = (s 0).X.topNullCondition (L 0).i ∧
      ∀ γ, ((s n).B.ofWeight γ).topNullCondition (L n).i' = ((s 0).B.ofWeight γ).topNullCondition (L 0).i' := by
    induction n with
    | zero => exact ⟨rfl, fun _ => rfl⟩
    | succ n ih =>
      exact ⟨by rw [(h n).X, ← ih.1, ← (k n).1]; rfl,
        fun γ => by rw [(h n).coneAckMembershipNe, ← ih.2, ← (k n).2]; rfl⟩
  exact ⟨(s 0).push (L 0), L, fun n => ⟨(hX n).1.symm, fun γ =>
    ((s 0).B.evalIdentityFinrankBoundEq (s 0).S.tgt.one (L 0).i' γ).trans ((hX n).2 γ).symm⟩,
    fun n Y => congrArg Y.topNullCondition (k n).1⟩

end ArithmeticProofFramework.ResidueGeometry.PerfectRingSrcTheory
