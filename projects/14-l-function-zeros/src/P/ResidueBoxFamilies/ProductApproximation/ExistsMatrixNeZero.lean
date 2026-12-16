module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.OrderReduction.RationalPointGtSqrt
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

private theorem famIdentity_24 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {Γ : ι × κ → Type} [∀ p, Fintype (Γ p)] (F : ∀ p, FamImpl w (Γ p))
    (X : MixedSampleSpace → ∀ p, Γ p) (hX : IsUniformLocal X) :
    (FamImpl.productSubmodules F).Y X = (FamImpl.productSubmodules fun i => FamImpl.productSubmodules fun a => F (i, a)).Y (fun o i a => X o (i, a)) := by
  obtain ⟨hU, hI⟩ := (iffCardSubmoduleIndep (E := fun p ω => X ω p)).mp hX
  have hx : ∀ p, IsPolarToInvariants ((F p).Y fun ω => X ω p) ∧ IsFixedByStabilizer (fun ω => X ω p) ((F p).Y fun ω => X ω p) :=
    fun p => ⟨matrixCondition_4 w.A.prod ((F p).mean _ (hU p)), (F p).fix _ (hU p)⟩
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership hI hx
  exact hK.spanIdentity_15 hmem

private theorem bijectiveGt {ι : Type} {Q q : ι → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => zMod_2 a d := by
  constructor
  · intro a b hab
    funext α
    have := congrFun hab α
    simpa [zMod_2] using this
  · intro b
    refine ⟨fun α => b α - ((d α).val : ZMod (Q α)), ?_⟩
    funext α
    simp [zMod_2]

private theorem sqrtBound_65 {N M : ℕ} {a b : ℝ} (ha : 0 ≤ a * Real.sqrt M) (hb : 0 ≤ b) :
    Real.sqrt (∑ _i : Fin N, (a * Real.sqrt M) ^ 2) ≤ (a + b) * Real.sqrt ((N * M : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq ha, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  have h1 := Real.sqrt_nonneg (N : ℝ)
  have h2 := Real.sqrt_nonneg (M : ℝ)
  nlinarith [mul_nonneg (mul_nonneg hb h1) h2]

theorem existsMatrixNeZero : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → MatrixInProof} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ realInProof_39 : ℝ}
    (N : ℕ) {ν : ℝ},
    ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e ≤ (sc.T ^ c)⁻¹ → NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).SubringLamCondition m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FamilyOperations.ElimBoundHRData S S₁ realInProof_39 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ N → (N : ℝ) ≤ S₁ → N * D ≤ S / 10 ^ 10 → R ^ 2 ≤ N → 1 ≤ ν + o → 1 ≤ Fintype.card σ →
    ∀ s : mvPolynomialInProof_2 w sc h η P q D R o ε,
      submoduleInProof_46 s.y ≤ ν →
      ∃ s' : mvPolynomialInProof_2 w sc h η (fun p : Fin N × σ => P p.2) (fun p : Fin N × σ => q p.2)
          (N * D + S₁ ^ 5 * Real.log S) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁)
          (Real.sqrt N * o + 1 / S₁) (ε + o₁ sc),
        s'.y = famBox_9 N s.y ∧ ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η P) s.y lo U δ →
          ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η fun p : Fin N × σ => P p.2) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ realInProof_39 N ν hT hce hSup hP hzcImpl hz hz1Impl cardInProof_128 hr hRS
    sqrtInProof_33 hDS hLogLeU hlo hPowLeZ hUT hN1 hNS transcendentalZMod commuteInProof_56 sqrtInProof_47 cardInProof_142 s hν
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.hPowBound_6
  have hS : (100 : ℝ) ≤ S := hr.hPowLeS
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have ho₁ : 0 ≤ o₁ sc := Real.rpow_nonneg (by linarith) _
  have toSInProof := rationalPointGtSqrt hr (by linarith) hNS (by linarith) s.rat hν commuteInProof_56 sqrtInProof_47
  refine ⟨⟨fun p => s.ζ p.2, fun p => s.good p.2, famBox_9 N s.y, rationalPointComapSubmodule (boxInProof_12 N) toSInProof, ?_⟩,
    rfl, ?_⟩
  · intro X hX
    have hActIdentity_5 := (CondSuccCondition.productSubmodules fun _ : Fin N => s.isOpenMemTarget).comapSubmodule (boxInProof_12 N (q := q)) X hX
    have hε : 0 ≤ ε * Real.sqrt (Fintype.card σ) := by
      obtain ⟨E, -, -, hE, -⟩ := finsuppIdentity (Box q) ∅
      exact le_trans dist_nonneg (s.isOpenMemTarget E hE)
    rw [famIdentity_24 (fun p : Fin N × σ => (s.ζ p.2).toFamImpl) X hX]
    refine le_trans hActIdentity_5 ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    exact sqrtBound_65 hε ho₁
  · intro δ hA Q _ hQq hQb J
    have hElimIdentity_3 : ∀ i : Fin N, Le zMod_2 (FamImpl.productSubmodules fun α => (J (i, α)).toNeZeroSubmoduleZModDigitsData.toFamImpl) s.y
        (δ * Real.sqrt (Fintype.card σ)) := fun i =>
      hA (fun α => Q (i, α)) (fun α => hQq (i, α))
        (fun α => ⟨(hQb (i, α)).1, (hQb (i, α)).2.trans (by linarith)⟩) (fun α => J (i, α))
    have hδ : 0 ≤ δ * Real.sqrt (Fintype.card σ) := by
      obtain ⟨E, -, -, hE, -⟩ := finsuppIdentity ((∀ α, ZMod (Q ((⟨0, by omega⟩ : Fin N), α))) × Box q) ∅
      exact le_trans dist_nonneg ((hElimIdentity_3 ⟨0, by omega⟩).2 (fun o => (E o).1) (fun o => (E o).2) hE)
    have hActIdentity_5 := actGt_2 (act := fun i => @zMod_2 σ (fun α => Q (i, α)) q)
      (F := fun i => FamImpl.productSubmodules fun α => (J (i, α)).toNeZeroSubmoduleZModDigitsData.toFamImpl) (G := fun _ => s.y)
      (δ := fun _ => δ * Real.sqrt (Fintype.card σ)) hElimIdentity_3
    refine ⟨fun d => bijectiveGt d, fun A X modInProof => ?_⟩
    have hA' : IsUniformLocal A := submoduleSubmoduleHA (E := A) (E' := X) modInProof
    let sh : (∀ p : Fin N × σ, ZMod (Q p)) × (∀ p : Fin N × σ, ZMod (q p.2)) ≃
        (∀ p : Fin N × σ, ZMod (Q p)) × (∀ p : Fin N × σ, ZMod (q p.2)) :=
      { toFun := fun c => (zMod_2 c.1 c.2, c.2)
        invFun := fun c => (fun p => c.1 p - ((c.2 p).val : ZMod (Q p)), c.2)
        left_inv := fun c => by ext p <;> simp [zMod_2]
        right_inv := fun c => by ext p <;> simp [zMod_2] }
    have hB : IsUniformLocal fun o => zMod_2 (A o) (X o) :=
      submoduleSubmoduleHA (E := fun o => zMod_2 (A o) (X o)) (E' := X) (submoduleIndep modInProof sh)
    let isUnitComap : (∀ p : Fin N × σ, ZMod (Q p)) × (∀ p : Fin N × σ, ZMod (q p.2)) ≃
        (∀ i : Fin N, ∀ α, ZMod (Q (i, α))) × (Fin N → Box q) :=
      { toFun := fun c => (fun i α => c.1 (i, α), boxInProof_3 N c.2)
        invFun := fun c => (fun p => c.1 p.1 p.2, fun p => c.2 p.1 p.2)
        left_inv := fun c => rfl
        right_inv := fun c => rfl }
    have hActIdentity_2 := submoduleIndep modInProof isUnitComap
    have hn := hActIdentity_5.2 (fun o i α => A o (i, α)) (fun o => boxInProof_3 N (X o)) hActIdentity_2
    rw [famIdentity_24 (fun p : Fin N × σ => (J p).toNeZeroSubmoduleZModDigitsData.toFamImpl) A hA',
      famIdentity_24 (fun p : Fin N × σ => (J p).toNeZeroSubmoduleZModDigitsData.toFamImpl) _ hB]
    refine le_trans hn ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    exact sqrtBound_65 hδ ho₁

end ArtinLSeries.BoxShearEstimates
