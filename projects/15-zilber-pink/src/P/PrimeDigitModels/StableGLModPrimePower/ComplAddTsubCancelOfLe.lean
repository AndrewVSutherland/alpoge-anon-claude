module

public import P.PrimeDigitModels.StableGLModPrimePower.AddIdentity

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (bijectiveGtZMod iffCardSubmoduleIndep)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {n : ℕ}

def zMod_71 (p n : ℕ) [Fact p.Prime] : ZMod (p ^ n) ≃ (Fin n → ZMod p) :=
  Equiv.ofBijective _ (bijectiveGtZMod n)

theorem zModIdentity_33 {i : ℕ} (hi : i < n) (v : Fin n → ZMod p) :
    digitAt p i ((zMod_71 p n).symm v) = v ⟨i, hi⟩ := by
  simpa [zMod_71] using
    congrFun (Equiv.ofBijective_apply_symm_apply _ (bijectiveGtZMod (p := p) n) v) ⟨i, hi⟩

private theorem indicatorIdentityIdentity_14 (D : PrimeDigitModel W) (γ : ℕ → ℝ → ℝ≥0) (E : MixedSampleSpace → Fin n → ZMod p) {i : ℕ}
    (hi : i < n) :
    D.weightedFiltration (γ i) (digitAt p i ∘ (zMod_71 p n).symm ∘ E) = D.weightedFiltration (γ i) fun ω => E ω ⟨i, hi⟩ :=
  congrArg _ (funext fun _ => zModIdentity_33 hi _)

def zMod_59 (D : PrimeDigitModel W) (γ : ℕ → ℝ → ℝ≥0) (E : MixedSampleSpace → Fin n → ZMod p) : W.M.F :=
  digitFiltration D n γ ((zMod_71 p n).symm ∘ E)

variable [W.IsDense] (D : PrimeDigitModel W) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedWeight p (γ i))
  (hγ' : ∀ i, IsBoundedWeight p (γ' i)) {E E' : MixedSampleSpace → Fin n → ZMod p}

omit [W.IsDense] in
theorem zModEqSpan {E : MixedSampleSpace → Fin n → ZMod p} {u : ℕ → W.M.F}
    (h : ∀ i : Fin n, D.weightedFiltration (γ i) (fun ω => E ω i) = u i) :
    zMod_59 D γ E = boxSum (Finset.range n) u :=
  spanIdentity fun i hi => (indicatorIdentityIdentity_14 D γ E (Finset.mem_range.1 hi)).trans (h ⟨i, _⟩)

theorem zModIdentity_106 (hE : IsUniformLocal E) : zMod_59 D (fun _ => 1) E = entropyFiltration W E := by
  rw [zMod_59, spanRangeIdentity_2 (D := D) (hE.comp (uniqueApplySymmApply _))]
  unfold entropyFiltration; congr 2; ext a b; exact (zMod_71 p n).symm.injective.eq_iff

theorem zModMembership_5 (hE : IsUniformLocal E) : ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧
    ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, IsBoundedWeight p (γ i)) → zMod_59 D γ E ∈ 𝒦 := by
  obtain ⟨𝒦, spanInProof_19, mem, -, -⟩ := D.flat (E := fun (α : Fin n) ω => E ω α) hE
  exact ⟨𝒦, spanInProof_19, fun γ hγ => (smulBox spanInProof_19).spanInProof fun i hi =>
    (indicatorIdentityIdentity_14 D γ E (Finset.mem_range.1 hi)).symm ▸ mem _ _ (hγ i)⟩

include hγ

theorem zMod_66 : IsCenteredEquivariant (zMod_59 (n := n) D γ) := by
  have h := spanRange_5 (D := D) (j := n) hγ
  exact ⟨h.eqv.comp (uniqueApplySymmApply _), fun _ hE => h.isCentered _ (hE.comp (uniqueApplySymmApply _))⟩

theorem zModIdentity_92 (hE : IsUniformLocal E) : zMod_59 D γ (fun ω => -E ω) = zMod_59 D γ E := by
  have hc := ((iffCardSubmoduleIndep (E := fun α ω => E ω α)).1 hE).1
  refine spanIdentity fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [indicatorIdentityIdentity_14 D γ _ hi, indicatorIdentityIdentity_14 D γ _ hi]
  simpa [neg_one_mul] using D.mvPolynomialIdentity (hγ i) (hc ⟨i, hi⟩) (c := -1) (neg_ne_zero.2 one_ne_zero)

include hγ'

theorem zModIdentity_89 (hE : IsUniformLocal E) : zMod_59 D (γ + γ') E = zMod_59 D γ E ⊞₂ zMod_59 D γ' E :=
  (spanRangeIdentity (D := D) hγ hγ' 0 (hE.comp (uniqueApplySymmApply _))).1

theorem zModEqSpan_4 (hE : IsUniformLocal (pairVariables E E')) : zMod_59 D γ E ⊞₂ zMod_59 D γ' E' = boxSum (Finset.range n) fun i =>
    D.weightedFiltration (γ i) (digitAt p i ∘ (zMod_71 p n).symm ∘ E) ⊞₂
      D.weightedFiltration (γ' i) (digitAt p i ∘ (zMod_71 p n).symm ∘ E') := by
  let F : Fin n ⊕ Fin n → MixedSampleSpace → ZMod p := Sum.elim (fun α ω => E ω α) (fun α ω => E' ω α)
  have hF : IsUniformLocal fun ω α => F α ω := by
    convert hE.comp
      (uniqueApplySymmApply (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (ZMod p)).symm) using 1
    funext ω α; cases α <;> rfl
  obtain ⟨𝒦, spanInProof_19, mem, -, -⟩ := D.flat hF
  refine spanIdentity_5 spanInProof_19 (fun i hi => ?_) fun i hi => ?_ <;> rw [Finset.mem_range] at hi
  · rw [indicatorIdentityIdentity_14 D γ E hi]; exact mem _ (Sum.inl ⟨i, hi⟩) (hγ i)
  · rw [indicatorIdentityIdentity_14 D γ' E' hi]; exact mem _ (Sum.inr ⟨i, hi⟩) (hγ' i)

theorem zMod_138 (h : ∀ i μ, γ i μ ≤ γ' i μ) : Le (zMod_59 (n := n) D γ) (zMod_59 D γ') := by
  intro E E' hE
  have hZImpl : IsUniformLocal fun ω (α : Fin n) => (E ω α, E' ω α) :=
    hE.comp (uniqueApplySymmApply (Equiv.arrowProdEquivProdArrow _ _ _).symm)
  have hc := ((iffCardSubmoduleIndep (E := fun α ω => (E ω α, E' ω α))).1 hZImpl).1
  rw [zModEqSpan_4 D hγ hγ' (submoduleHA (addGt_12 hE)), zModEqSpan_4 D hγ hγ' hE]
  refine spanIdentity fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [indicatorIdentityIdentity_14 D γ _ hi, indicatorIdentityIdentity_14 D γ' _ hi, indicatorIdentityIdentity_14 D γ _ hi]
  exact D.le (hγ i) (hγ' i) (fun μ _ => h i μ) _ _ (hc ⟨i, hi⟩)

theorem zModIdentity_44 {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hLamBound_3 : ∀ i μ, γ i μ ≤ ϱ) (hE : IsUniformLocal (pairVariables E E')) :
    projFixedByStabilizer E (zMod_59 D γ E' ⊞₂ zMod_59 D γ' fun ω => E ω + E' ω) = zMod_59 D (γ' ⊓ γ) E := by
  set δ : ℕ → ℝ → ℝ≥0 := γ' ⊓ γ with hδ
  set α : ℕ → ℝ → ℝ≥0 := ϱ⁻¹ • (γ - δ) with hα
  have hMinIdentity : ∀ i, IsBoundedWeight p (δ i) := fun i => (hγ' i).min (hγ i).1
  have pb : ∀ i, IsBoundedWeight p ((γ' - δ) i) := fun i => (hγ' i).intermediateFieldGt (hMinIdentity i).1
  have subringInProof_22 : ∀ i, IsBoundedWeight p ((γ - δ) i) := fun i => (hγ i).intermediateFieldGt (hMinIdentity i).1
  have pa : ∀ i, IsBoundedWeight p (α i) := fun i => (subringInProof_22 i).smul ϱ⁻¹
  have pc : ∀ i, IsBoundedWeight p ((1 - α) i) := fun i => (IsBoundedWeight.const 1).intermediateFieldGt (pa i).1
  have hEImpl := submoduleHASubmodule hE
  have toFunInvFun_2 : ∀ u : MixedSampleSpace → Fin n → ZMod p, IsUniformLocal u →
      zMod_59 D γ' u = zMod_59 D δ u ⊞₂ zMod_59 D (γ' - δ) u := fun u hu => by
    rw [← zModIdentity_89 D hMinIdentity pb hu]; congr 1; funext i μ; exact (add_tsub_cancel_of_le inf_le_left).symm
  have valuationEqOne_5 : zMod_59 D γ E' = zMod_59 D δ E' ⊞₂ ϱ • zMod_59 D α E' := by
    have hs : ϱ • zMod_59 D α E' = zMod_59 D (ϱ • α) E' :=
      (spanRangeIdentity (D := D) pa pa ϱ (hEImpl.comp (uniqueApplySymmApply _))).2.1.symm
    rw [hs, hα, smul_inv_smul₀ h0, ← zModIdentity_89 D hMinIdentity subringInProof_22 hEImpl]; congr 1; funext i μ
    exact (add_tsub_cancel_of_le inf_le_right).symm
  have compl (u : MixedSampleSpace → Fin n → ZMod p) (hu : IsUniformLocal u) : zMod_59 D α u ⊞₂ zMod_59 D (1 - α) u = entropyFiltration W u := by
    rw [← zModIdentity_89 D pa pc hu, ← zModIdentity_106 D hu]; congr 1; funext i μ
    refine add_tsub_cancel_of_le ?_
    calc α i μ = ϱ⁻¹ * (γ i μ - δ i μ) := rfl
      _ ≤ ϱ⁻¹ * ϱ := by gcongr; exact tsub_le_self.trans (hLamBound_3 i μ)
      _ = 1 := inv_mul_cancel₀ h0
  have z : ∀ i μ, (γ' - δ) i μ * α i μ = 0 := fun i μ => by
    rcases le_total (γ' i μ) (γ i μ) with h | h <;> simp [hδ, hα, h]
  rw [valuationEqOne_5, toFunInvFun_2 _ (submoduleHASubmodule (addGt_2 hE))]
  refine addIdentity_56 (zMod_66 D pa) (zMod_66 D pc) (zMod_66 D hMinIdentity) (zMod_66 D pb)
    ⟨fun g u hu => ?_, fun u hu => ?_⟩ (zMod_138 D pc pc fun _ _ => le_rfl)
    (zMod_138 D hMinIdentity hMinIdentity fun _ _ => le_rfl) (fun u u' hu => ?_) (fun _ hu => zModIdentity_92 D hMinIdentity hu) compl
    (fun u hu => ?_) (fun u hu => ?_) ϱ hE
  · rw [← toFunInvFun_2 _ hu, ← toFunInvFun_2 _ (hu.locInProof g)]; exact (zMod_66 D hγ').eqv g u hu
  · rw [← toFunInvFun_2 _ hu]; exact (zMod_66 D hγ').isCentered u hu
  · dsimp only; rw [← toFunInvFun_2 _ (submoduleHASubmodule hu)]; exact zMod_138 D hMinIdentity hγ' (fun i μ => inf_le_left) u u' hu
  · obtain ⟨𝒦, spanInProof_19, m⟩ := zModMembership_5 D hu
    rw [← compl u hu]; exact (spanInProof_19.add _ (m _ pa) _ (m _ pc) _ (m _ hMinIdentity)).le
  · obtain ⟨𝒦, spanInProof_19, m⟩ := zModMembership_5 D hu
    rw [← compl u hu, spanInProof_19.add _ (m _ pa) _ (m _ pc) _ (m _ pb)]
    have := (spanRangeIdentity (D := D) (j := n) pb pa 0 (hu.comp (uniqueApplySymmApply (zMod_71 p n).symm))).2.2
    simp only [← NNReal.coe_mul, z, NNReal.coe_zero, MeasureTheory.integral_zero,
      Finset.sum_const_zero] at this
    change conePairing (zMod_59 D (γ' - δ) u) (zMod_59 D α u) = 0 at this
    rw [this, zero_add]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
