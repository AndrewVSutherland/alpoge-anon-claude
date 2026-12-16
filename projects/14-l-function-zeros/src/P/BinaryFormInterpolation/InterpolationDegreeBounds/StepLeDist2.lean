module

public import P.BinaryFormInterpolation.InterpolationDegreeBounds.AbsAddLeGcongr
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.SubIdentity
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.NatAbsIdentity
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.StepLeAevalIdentity

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction MeasureTheory

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

namespace InfLeSupIntegralBiUnionFinsetTheory

theorem subBound_46 {L : Type*} [CompleteRankLattice L] {S Y Z : L} (hS : S ≤ Y) :
    val S - val (S ⊓ Z) ≤ RealValuedLattice.rankDistance Z Y := by
  have m := RealValuedLattice.val_sup_add_val_inf S Z
  have h1 : val (S ⊔ Z) ≤ val (Z ⊔ Y) := RealValuedLattice.strict.monotone (sup_le (le_sup_right.trans' hS) le_sup_left)
  have h2 : val (Z ⊓ Y) ≤ val Z := RealValuedLattice.strict.monotone inf_le_left
  unfold RealValuedLattice.rankDistance
  linarith

theorem mEqN_5 {m n : ℕ} {a : ℝ} (hm : a ∈ Set.Ioc ((m : ℝ) - 1) m) (hn : a ∈ Set.Ioc ((n : ℝ) - 1) n) :
    m = n := by
  have h1 : ⌈a⌉ = (m : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hm.1], by push_cast; exact hm.2⟩
  have h2 : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hn.1], by push_cast; exact hn.2⟩
  exact_mod_cast h1.symm.trans h2

end InfLeSupIntegralBiUnionFinsetTheory

open InfLeSupIntegralBiUnionFinsetTheory BoundCondition in
theorem stepLeDist (hM : M.mass = 1) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b intermediateFieldFrame : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * intermediateFieldFrame) {θ : ℝ} (hθ : 0 ≤ θ) (hBStrictBound : θ < b)
    (htop : ∀ x ≤ -κ * ((intermediateFieldFrame : ℝ) - b), c.step x = SaturatedFamily.const ⊤)
    (hbot : ∀ x > κ * ((intermediateFieldFrame : ℝ) - b), c.step x = SaturatedFamily.const ⊥) {z : M.F} (hz : IsIntegerStepWithin z intermediateFieldFrame) {q : ℕ} (hq : 2 * intermediateFieldFrame ≤ q) :
    ((q : ℝ) - (2 * intermediateFieldFrame : ℕ)) * subInProof_95 g intermediateFieldFrame b (fun i => c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))) z ≤
      √(q : ℝ) * dist (subInProof_25 (z.shift intermediateFieldFrame) q) (aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q) := by
  classical
  have hlev : ∀ n : ℕ, 2 * intermediateFieldFrame ≤ n → n ≤ q →
      subInProof_95 g intermediateFieldFrame b (fun i => c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))) z ≤
        RealValuedLattice.rankDistance ((subInProof_25 (z.shift intermediateFieldFrame) q).step (n : ℝ)) ((aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ)) := by
    intro n hn hnq
    have h := subBound_46 (Z := (subInProof_25 (z.shift intermediateFieldFrame) q).step (n : ℝ))
      (stepLeAevalIdentity c hg hκ hb finiteIndexInProof_16 hθ hBStrictBound htop hn hnq)
    rw [FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq] at h
    have hc := subIdentity_97 (M := M) (k := n - 2 * intermediateFieldFrame) (q := q) (by omega)
      (subInProof_93 g intermediateFieldFrame b fun i => c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))) (mulEqPrime z intermediateFieldFrame)
    rw [← natAbsEqMul_3 hz hn hnq] at hc
    unfold subInProof_95
    linarith
  have hint := L2Filtration.integrableLeDist (subInProof_25 (z.shift intermediateFieldFrame) q) (aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q)
  have hconst : ∀ n : ℕ, ∀ a ∈ Set.Ioc ((n : ℝ) - 1) n,
      RealValuedLattice.rankDistance ((subInProof_25 (z.shift intermediateFieldFrame) q).step a) ((aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q).step a) =
        RealValuedLattice.rankDistance ((subInProof_25 (z.shift intermediateFieldFrame) q).step (n : ℝ)) ((aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ)) := by
    intro n a ha
    have hc : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [ha.1], by push_cast; exact ha.2⟩
    rw [natAbsIdentity_22 hz q a, aevalIdentityIdentity_60 c hg hκ b intermediateFieldFrame θ q a, hc, Int.cast_natCast]
  have hpiece : ∀ n : ℕ, ∫ a in Set.Ioc ((n : ℝ) - 1) n,
      RealValuedLattice.rankDistance ((subInProof_25 (z.shift intermediateFieldFrame) q).step a) ((aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q).step a) =
        RealValuedLattice.rankDistance ((subInProof_25 (z.shift intermediateFieldFrame) q).step (n : ℝ)) ((aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ)) := by
    intro n
    rw [setIntegral_congr_fun measurableSet_Ioc (hconst n), setIntegral_const]
    simp [Measure.real, Real.volume_Ioc]
  have hnn : ∀ a, 0 ≤ RealValuedLattice.rankDistance ((subInProof_25 (z.shift intermediateFieldFrame) q).step a) ((aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q).step a) :=
    fun a => sub_nonneg.2 (RealValuedLattice.strict.monotone inf_le_sup)
  have hdisj : Set.Pairwise (↑(Finset.Ioc (2 * intermediateFieldFrame) q) : Set ℕ)
      (Function.onFun Disjoint fun n : ℕ => Set.Ioc ((n : ℝ) - 1) n) := by
    intro m _ n _ hmn
    rw [Function.onFun, Set.disjoint_left]
    intro a ha hb
    exact hmn (mEqN_5 ha hb)
  have hsum : ∑ n ∈ Finset.Ioc (2 * intermediateFieldFrame) q,
      RealValuedLattice.rankDistance ((subInProof_25 (z.shift intermediateFieldFrame) q).step (n : ℝ)) ((aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ)) ≤
        ∫ a, RealValuedLattice.rankDistance ((subInProof_25 (z.shift intermediateFieldFrame) q).step a) ((aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q).step a) := by
    rw [← Finset.sum_congr rfl fun n _ => hpiece n,
      ← integral_biUnion_finset _ (fun n _ => measurableSet_Ioc) hdisj fun n _ => hint.1.integrableOn]
    exact setIntegral_le_integral hint.1 (ae_of_all _ hnn)
  have hcard : (((Finset.Ioc (2 * intermediateFieldFrame) q).card : ℕ) : ℝ) = (q : ℝ) - (2 * intermediateFieldFrame : ℕ) := by
    rw [Nat.card_Ioc, Nat.cast_sub hq]
  have hlowImpl : ((q : ℝ) - (2 * intermediateFieldFrame : ℕ)) * subInProof_95 g intermediateFieldFrame b (fun i => c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))) z ≤
      ∑ n ∈ Finset.Ioc (2 * intermediateFieldFrame) q,
        RealValuedLattice.rankDistance ((subInProof_25 (z.shift intermediateFieldFrame) q).step (n : ℝ)) ((aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ)) := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    exact hlev n (by omega) hn.2
  have hENNRealGt : ArithmeticProofFramework.totalRank (M.Sub (Fin q)) = q := by
    rw [FiniteMassSubmoduleSystem.subEqCard_3, hM]
    simp
  calc _ ≤ _ := hlowImpl
    _ ≤ _ := hsum
    _ ≤ √(ArithmeticProofFramework.totalRank (M.Sub (Fin q))) * dist (subInProof_25 (z.shift intermediateFieldFrame) q) (aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q) := hint.2
    _ = _ := by rw [hENNRealGt]

end ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54
