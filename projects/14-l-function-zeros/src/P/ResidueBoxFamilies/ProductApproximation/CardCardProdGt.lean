module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.FamilyOperations.ActGt
public import P.BoxTileEstimates.TiledBoxFamilies.SpanIdentity
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PermCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ}

theorem famIdentity_5 {Γ : Fin N × σ → Type} [∀ p, Fintype (Γ p)] (G : ∀ p, FamImpl w (Γ p))
    (Z : MixedSampleSpace → ∀ p, Γ p) (hZImpl : IsUniformLocal Z) :
    (FamImpl.productSubmodules G).Y Z = (FamImpl.productSubmodules fun i : Fin N => FamImpl.productSubmodules fun α : σ => G (i, α)).Y fun o i α => Z o (i, α) := by
  obtain ⟨hU, hI⟩ := (iffCardSubmoduleIndep (E := fun p o => Z o p)).mp hZImpl
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership hI (x := fun p => (G p).Y fun o => Z o p)
    fun p => ⟨matrixCondition_4 w.A.prod ((G p).mean _ (hU p)), (G p).fix _ (hU p)⟩
  show boxSum Finset.univ (fun p => (G p).Y fun o => Z o p) =
    boxSum Finset.univ fun i => boxSum Finset.univ fun α => (G (i, α)).Y fun o => Z o (i, α)
  have hswap := spanIdentity_42 hK (fun p => (G p).Y fun o => Z o p) hmem
    (Prod.swap : σ × Fin N → Fin N × σ) Finset.univ fun i _ j _ h => Prod.swap_injective h
  rw [Finset.image_univ_of_surjective Prod.swap_surjective] at hswap
  exact hswap.symm.trans (spanIdentity_35 hK (fun k : σ × Fin N => (G k.swap).Y fun o => Z o k.swap)
    fun k => hmem _)

theorem sqrtIdentity_13 (N c : ℕ) {e : ℝ} (h0 : 0 ≤ e * Real.sqrt c) :
    Real.sqrt (∑ _i : Fin N, (e * Real.sqrt c) ^ 2) = e * Real.sqrt ((N * c : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq h0, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

theorem cardCardProdGt {sc : UltrafilterTendstoAtTopRepData} {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : FamImpl w (Box q)}
    {lo U δ : ℝ} (hN1 : 1 ≤ N) (hA : ResidueFamilyEstimates.AlgebraMapCondition_2 sc p y lo U δ) :
    ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun r : Fin N × σ => p r.2) (famBox_9 N y) lo U δ := by
  intro Q _ hQ hLogEqMulLeMulOfNonnegLeft J
  have hCardIdentity_6 : (Fintype.card (Fin N × σ) : ℝ) = ((N * Fintype.card σ : ℕ) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hi : ∀ i : Fin N, Le zMod_2 (FamImpl.productSubmodules fun α => (J (i, α)).toNeZeroSubmoduleZModDigitsData.toFamImpl) y
      (δ * Real.sqrt (Fintype.card σ)) := fun i =>
    hA (fun α => Q (i, α)) (fun α => hQ (i, α)) (fun α => hLogEqMulLeMulOfNonnegLeft (i, α)) fun α => J (i, α)
  have hpi := OfNatNeZeroOfNatTheory.actGt_2 hi
  refine ⟨fun d => (Equiv.addRight fun r => ((d r).val : ZMod (Q r))).bijective, ?_⟩
  intro A X modInProof
  let e : ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) ≃
      ((∀ i : Fin N, ∀ α : σ, ZMod (Q (i, α))) × (Fin N → Box q)) :=
    { toFun := fun V => (fun i α => V.1 (i, α), fun i α => V.2 (i, α))
      invFun := fun W => (fun r => W.1 r.1 r.2, fun r => W.2 r.1 r.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) ≃
      (∀ i : Fin N, (∀ α : σ, ZMod (Q (i, α))) × Box q) :=
    { toFun := fun V i => (fun α => V.1 (i, α), fun α => V.2 (i, α))
      invFun := fun W => (fun r => (W r.1).1 r.2, fun r => (W r.1).2 r.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g : ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) ≃
      ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) :=
    { toFun := fun V => (V.1 + fun r => ((V.2 r).val : ZMod (Q r)), V.2)
      invFun := fun V => (V.1 - fun r => ((V.2 r).val : ZMod (Q r)), V.2)
      left_inv := fun V => Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun V => Prod.ext (sub_add_cancel _ _) rfl }
  have hYMembership : IsUniformLocal A := submoduleSubmoduleHA (E := A) (E' := X) modInProof
  have hact : IsUniformLocal fun o => zMod_2 (A o) (X o) := submoduleSubmoduleHA (E' := X) (submoduleIndep modInProof g)
  have hlev := ((iffCardSubmoduleIndep (E := fun i o => ((fun α => A o (i, α)), fun α => X o (i, α)))).mp
    (submoduleIndep modInProof e₂)).1 ⟨0, hN1⟩
  have h0 : 0 ≤ δ * Real.sqrt (Fintype.card σ) := dist_nonneg.trans ((hi ⟨0, hN1⟩).2 _ _ hlev)
  have key := hpi.2 (fun o i α => A o (i, α)) (fun o => boxInProof_3 N (X o)) (submoduleIndep modInProof e)
  rw [famIdentity_5 _ A hYMembership, famIdentity_5 _ (fun o => zMod_2 (A o) (X o)) hact]
  exact key.trans_eq ((sqrtIdentity_13 N _ h0).trans (by rw [hCardIdentity_6]))

end ArtinLSeries.CutOutInWeightImpl.PermCondition
