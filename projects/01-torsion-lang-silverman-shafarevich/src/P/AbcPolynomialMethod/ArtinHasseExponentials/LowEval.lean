import P.AbcPolynomialMethod.ArtinHasseExponentials.PrimeNeZeroCondition

open Filter Topology
noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules

private theorem evalBoundInProof_7 {α : Type} {L : Type*} [Lattice L] {g h : α → L} (hgh : ∀ a, g a ≤ h a)
    (x : submoduleInProof_6 α) : x.eval g ≤ x.eval h := by
  induction x with
  | atom a => exact hgh a
  | sup x y hx hy => exact sup_le_sup hx hy
  | inf x y hx hy => exact inf_le_inf hx hy

private theorem subLeAdd_21 {L : Type*} [Lattice L] [RealValuedLattice L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊔ a') - val (b ⊔ b') ≤ (val a - val b) + (val a' - val b') := by
  have := RealValuedLattice.strictMonotoneLe (inf_le_inf h h')
  linarith [RealValuedLattice.val_sup_add_val_inf a a', RealValuedLattice.val_sup_add_val_inf b b']

private theorem subLeAdd {L : Type*} [Lattice L] [RealValuedLattice L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊓ a') - val (b ⊓ b') ≤ (val a - val b) + (val a' - val b') := by
  have := RealValuedLattice.strictMonotoneLe (sup_le_sup h h')
  linarith [RealValuedLattice.val_sup_add_val_inf a a', RealValuedLattice.val_sup_add_val_inf b b']

private theorem tendstoGt_40 {L : Type*} [Lattice L] [RealValuedLattice L] (op : L → L → L)
    (mono : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → op b b' ≤ op a a')
    (bound : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → val (op a a') - val (op b b') ≤ (val a - val b) + (val a' - val b'))
    {u v : ℝ → L} {u₀ v₀ : L} (minimalPeriodInProof : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u₀ ≤ u ε) (hv₀ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), v₀ ≤ v ε)
    (hu : Tendsto (fun ε => val (u ε)) (𝓝[>] 0) (𝓝 (val u₀)))
    (hvImpl : Tendsto (fun ε => val (v ε)) (𝓝[>] 0) (𝓝 (val v₀))) :
    Tendsto (fun ε => val (op (u ε) (v ε))) (𝓝[>] 0) (𝓝 (val (op u₀ v₀))) := by
  have hupImpl := (tendsto_const_nhds (x := val (op u₀ v₀))).add ((hu.sub_const (val u₀)).add (hvImpl.sub_const (val v₀)))
  simp only [sub_self, add_zero] at hupImpl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupImpl ?_ ?_
  · filter_upwards [minimalPeriodInProof, hv₀] with ε h h' using RealValuedLattice.strictMonotoneLe (mono h h')
  · filter_upwards [minimalPeriodInProof, hv₀] with ε h h'
    linarith [bound h h']

private theorem tendstoGtStep_16 {L : Type*} [CompleteRankLattice L] (y : L2Filtration L) (c : ℝ) :
    Tendsto (fun ε => val (y.step (c - ε))) (𝓝[>] 0) (𝓝 (val (y.step c))) := by
  have : Nonempty (Set.Iio c) := ⟨⟨c - 1, by simp⟩⟩
  have hIsGLBEqBy : IsGLB (Set.range fun b : Set.Iio c => val (y.step b)) (val (y.step c)) := by
    have h := CompleteRankLattice.isGLBGt (y.anti.comp_monotone (fun _ _ h => h : Monotone ((↑) : Set.Iio c → ℝ))).directed_ge
    rwa [Function.comp_def, iInf_subtype'', ← y.left c] at h
  refine tendsto_order.2 ⟨fun a' ha' => ?_, fun a' ha' => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ha'.trans_le (RealValuedLattice.strictMonotoneLe (y.anti (by linarith)))
  · obtain ⟨_, ⟨⟨b, hb⟩, rfl⟩, -, hlt⟩ := hIsGLBEqBy.exists_between ha'
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (Set.mem_Iio.1 hb))] with ε hε
    exact (RealValuedLattice.strictMonotoneLe (y.anti (show b ≤ c - ε by linarith [hε.2]))).trans_lt hlt

theorem lowEval : SubmoduleTendstoCondition_2 := by
  intro α L _ x f b
  have low : ∀ z : submoduleInProof_6 α, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      z.eval (fun a => (f a).step (b a)) ≤ z.eval (fun a => (f a).step (b a - ε)) := fun z => by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact evalBoundInProof_7 (fun a => (f a).anti (by linarith)) z
  induction x with
  | atom a => exact tendstoGtStep_16 (f a) (b a)
  | sup x y hx hy => exact tendstoGt_40 (· ⊔ ·) sup_le_sup subLeAdd_21 (low x) (low y) hx hy
  | inf x y hx hy => exact tendstoGt_40 (· ⊓ ·) inf_le_inf subLeAdd (low x) (low y) hx hy

end Arithmetic.AllDegreesForm.MixedDepthWittComparison
