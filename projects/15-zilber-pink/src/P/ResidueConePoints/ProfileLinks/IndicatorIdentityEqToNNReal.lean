module
public import P.PrimeDigitModels.DigitModelConstruction.PrimeDigitModel
public import P.PrimeDigitModels.DigitModelConstruction.MeasureIdentity
public import P.PrimeDigitModels.FibRadiusFormulas.PowEqToNNReal

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 DupNamespaceIsDenseTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W)

theorem indicatorIdentityEqToNNReal {e e' : MixedSampleSpace → ZMod p} (he : IsUniformLocal (pairVariables e e')) {Δ : Type} {Z : MixedSampleSpace → Δ}
    (hZImpl : Indep (pairVariables e e') Z) (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, IsBoundedWeight p (d v)) (hc : ∀ v, IsBoundedWeight p (c v)) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, IsFixedByStabilizer Z (y v)) (s : OnePoint (ZMod p)) :
    radius (fibZMod p N (fun v => (D.weightedFiltration (d v) (onePointZMod e e' v) ⊞₂ (D.weightedFiltration (c v) e ⊞₂ D.weightedFiltration (c v) e')) ⊞₂ y v) s) ^ 2 =
      ∫ μ, (2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
          ((μ.toNNReal * onePointZMod_7 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2) ∂D.m +
        radius (fibZMod p N y s) ^ 2 := by
  classical
  set E : Fin 2 → MixedSampleSpace → ZMod p := ![e, e']
  have hEE : IsUniformLocal fun ω α => E α ω := by
    have h := ExportDependsOnTheory.submoduleIndep he (finTwoArrowEquiv (ZMod p)).symm
    convert h using 2 with ω
    funext α
    fin_cases α <;> simp [E, pairVariables]
  obtain ⟨B, hRangeIdentity_58, hByIdentity_3⟩ := IsUniformLocal.rangeIdentity he hZImpl
  have hB : B.Is fun ω α => E α ω := by
    unfold FamElimInrDepNilData.Is at hRangeIdentity_58 ⊢
    rw [← hRangeIdentity_58]
    ext a b
    change (fun α => E α a) = (fun α => E α b) ↔ pairVariables e e' a = pairVariables e e' b
    constructor
    · intro h
      exact Prod.ext (congrFun h 0) (congrFun h 1)
    · intro h
      have h1 : e a = e b := congrArg Prod.fst h
      have h2 : e' a = e' b := congrArg Prod.snd h
      funext α
      fin_cases α <;> simp [E, h1, h2]
  obtain ⟨B', hm, hF, -, hH⟩ := D.subringDistinct hEE hB
  have hInlIdentityEqMemRange : ∀ v : OnePoint (ZMod p), IsSupportedBelow p 2 (pointVector v) := by
    intro v l hl
    rw [Finsupp.mem_support_iff] at hl
    rw [Finset.mem_range]
    by_contra h2
    apply hl
    have h0 : l ≠ 0 := by omega
    have h1 : l ≠ 1 := by omega
    induction v using OnePoint.rec with
    | infty => simp [pointVector, ArithmeticProofFramework.ResidueGeometry.e, Finsupp.single_apply, Ne.symm h1]
    | coe s => simp [pointVector, ArithmeticProofFramework.ResidueGeometry.e, Finsupp.single_apply, Ne.symm h0, Ne.symm h1]
  have hlinImpl : ∀ γ, IsBoundedWeight p γ → ∀ v, B'.F γ (pointVector v) = D.weightedFiltration γ (onePointZMod e e' v) := by
    intro γ hγ v
    rw [hF γ (pointVector v) hγ (valueNeZero_5 v) (hInlIdentityEqMemRange v)]
    congr 1
    funext ω
    induction v using OnePoint.rec with
    | infty => simp [pointVector, onePointZMod, Fin.sum_univ_two, E, ArithmeticProofFramework.ResidueGeometry.e]
    | coe s => simp [pointVector, onePointZMod, Fin.sum_univ_two, E, ArithmeticProofFramework.ResidueGeometry.e, ZMod.natCast_zmod_val]
  have hV : ∀ γ, IsBoundedWeight p γ → OnePointMeasurableRealToNNRealTheory.V B' γ = D.weightedFiltration γ e ⊞₂ D.weightedFiltration γ e' := by
    intro γ hγ
    unfold OnePointMeasurableRealToNNRealTheory.V
    have i0 : IsSupportedBelow p 2 (ArithmeticProofFramework.ResidueGeometry.e p 0) := by
      intro l hl
      simp [ArithmeticProofFramework.ResidueGeometry.e, Finsupp.support_single_ne_zero] at hl
      simp [hl]
    have i1Impl : IsSupportedBelow p 2 (ArithmeticProofFramework.ResidueGeometry.e p 1) := by
      intro l hl
      simp [ArithmeticProofFramework.ResidueGeometry.e, Finsupp.support_single_ne_zero] at hl
      simp [hl]
    rw [hF γ _ hγ (valueNeZero_3 0) i0, hF γ _ hγ (valueNeZero_3 1) i1Impl]
    congr 2 <;> funext ω <;> simp [Fin.sum_univ_two, E, ArithmeticProofFramework.ResidueGeometry.e]
  have hunif : ∀ s : OnePoint (ZMod p), IsUniformLocal (onePointZMod (p := p) e e' s) := by
    intro s
    induction s using OnePoint.rec with
    | infty => exact ExportDependsOnTheory.submoduleHASubmodule he
    | coe s =>
      let f : ZMod p × ZMod p →+ ZMod p :=
        AddMonoidHom.fst _ _ + (AddMonoidHom.mulLeft ((s.val : ZMod p))).comp (AddMonoidHom.snd _ _)
      have hf : Function.Surjective f := fun a => ⟨(a, 0), by simp [f]⟩
      have h := IsUniformLocal.comp he (cardEqFintypeCardCardSubtype f hf)
      convert h using 1
      funext ω
      simp [f, onePointZMod, pairVariables]
  have hon : ∀ s : OnePoint (ZMod p), ∀ γ, IsBoundedWeight p γ →
      IsPolarToInvariants (D.weightedFiltration γ (onePointZMod e e' s)) ∧ B.subringInProof_3 (D.weightedFiltration γ (onePointZMod e e' s)) := by
    intro s γ hγ
    have hu : IsUniformLocal fun ω (_ : Unit) => onePointZMod (p := p) e e' s ω := by
      have h := ExportDependsOnTheory.submoduleIndep (hunif s) (Equiv.funUnique Unit (ZMod p)).symm
      convert h using 2 with ω
      funext u
      simp
    obtain ⟨𝒦, -, hmem, hK, -⟩ := D.flat (E := fun (_ : Unit) => onePointZMod (p := p) e e' s) hu
    have hx := hK _ (hmem γ () hγ)
    refine ⟨hx.1, IsFixedByStabilizer.on hx.2 ?_⟩
    unfold FamElimInrDepNilData.SetoidKerCondition
    rw [← hRangeIdentity_58]
    intro a b hab
    change pairVariables e e' a = pairVariables e e' b at hab
    have h1 : e a = e b := congrArg Prod.fst hab
    have h2 : e' a = e' b := congrArg Prod.snd hab
    change (fun _ : Unit => onePointZMod (p := p) e e' s a) = fun _ : Unit => onePointZMod (p := p) e e' s b
    induction s using OnePoint.rec with
    | infty => simp [onePointZMod, h2]
    | coe s => simp [onePointZMod, h1, h2]
  have hform : ∀ s : OnePoint (ZMod p), (∀ l, 2 ≤ l → pointCovector s (Finsupp.single l 1) = 0) ∧ pointCovector s ≠ 0 := by
    intro s
    refine ⟨fun l hl => ?_, fun h => ?_⟩
    · have h0 : l ≠ 0 := by omega
      have h1 : l ≠ 1 := by omega
      induction s using OnePoint.rec with
      | infty => simp [pointCovector, coordFunctional, Finsupp.single_apply, Ne.symm h0]
      | coe s => simp [pointCovector, coordFunctional, Finsupp.single_apply, Ne.symm h0, Ne.symm h1]
    · have h1 := (iffSubgroupZModAtTop (s := s) (t := OnePoint.infty)).1 (by rw [h]; rfl)
      have h2 := (iffSubgroupZModAtTop (s := s) (t := ((0 : ZMod p) : OnePoint (ZMod p)))).1 (by rw [h]; rfl)
      rw [h1] at h2
      exact OnePoint.infty_ne_coe _ h2
  have hpos : ∀ v ∈ N, ∀ γ, IsBoundedWeight p γ → OnePointMeasurableRealToNNRealTheory.ElimInrCondition_2 B' γ (y v) := by
    intro v hvImpl γ hγ s
    have hoff : B.subalgebraMvPolynomial W (y v) := IsFixedByStabilizer.existsMvPolynomialAeval (hy v hvImpl) hByIdentity_3
    constructor
    · have h := hon s γ hγ
      change 0 ≤ conePairing (y v) (B'.F γ (pointVector s))
      rw [hlinImpl γ hγ s, matrixIdentity, matrixEqZero_8 h.1 h.2 hoff]
    · have h := hH γ (pointCovector s) hγ (hform s).1 (hform s).2
      change 0 ≤ conePairing (y v) (B'.H γ (pointCovector s))
      rw [matrixIdentity, matrixEqZero_8 h.1 h.2 hoff]
  have hPolynomialMembership : fibZMod p N (fun v => (D.weightedFiltration (d v) (onePointZMod e e' v) ⊞₂ (D.weightedFiltration (c v) e ⊞₂ D.weightedFiltration (c v) e')) ⊞₂ y v) s =
      fibZMod p N (fun v => (OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B' (d v) v ⊞₂ OnePointMeasurableRealToNNRealTheory.V B' (c v)) ⊞₂ y v) s := by
    congr 1
    funext v
    rw [hV (c v) (hc v)]
    change _ = (B'.F (d v) (pointVector v) ⊞₂ _) ⊞₂ y v
    rw [hlinImpl (d v) (hd v) v]
  rw [hPolynomialMembership, powEqToNNReal B' N d c hd hc hpos s, hm]

end ZeroFreeHalfPlane.Cone
