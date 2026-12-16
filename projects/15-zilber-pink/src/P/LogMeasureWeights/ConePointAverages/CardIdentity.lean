module
public import P.LogMeasureWeights.ConePointAverages.CardGam
import P.PrimeDigitModels.StableGLModPrimePower.SubmoduleMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p)))

private theorem matrixBound_194 (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) (u : M.F) :
    ∑ v ∈ N, conePairing (z v) u ≤ conePairing (fibZMod p N z s) u := by
  have h := matrixBound_6 p (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v))
    (onePointEmbedding (K := PrimeFieldClosure p) p s) u
  rw [Finset.sum_map] at h
  simpa only [OnePointMeasurableRealToNNRealTheory.invFunEqU, fibZMod] using h

private theorem foldrEqMatrix {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {𝒦 : Set X} (spanInProof_19 : SmulBoxMatrixInfixlData 𝒦)
    {x : X} (hx : x ∈ 𝒦) : ∀ l : List X, (∀ y ∈ l, y ∈ 𝒦) →
      l.foldr (· ⊞₂ ·) 0 ∈ 𝒦 ∧ conePairing x (l.foldr (· ⊞₂ ·) 0) = (l.map (conePairing x)).sum
  | [], _ => ⟨spanInProof_19.zero, by simp⟩
  | y :: l, hl => by
    have hy : y ∈ 𝒦 := hl y (by simp)
    obtain ⟨hm, he⟩ := foldrEqMatrix spanInProof_19 hx l fun w hw => hl w (by simp [hw])
    refine ⟨spanInProof_19.box y hy _ hm, ?_⟩
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [spanInProof_19.add y hy _ hm x hx, he]

private theorem matrixBound_41 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (z : X) :
    ∀ l : List X, (l.map (conePairing z)).sum ≤ conePairing z (l.foldr (· ⊞₂ ·) 0)
  | [] => by simp
  | y :: l => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact (add_le_add (le_refl _) (matrixBound_41 z l)).trans (matrixBound z y _)

theorem subfieldSubmoduleIdentity (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) :
    (subfieldInvFun N z).ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s) = fibZMod p N z s := by
  rw [subfieldInvFun, submoduleIdentity_2]
  rfl

theorem submonoidEnd_4 (z : OnePoint (ZMod p) → M.F) :
    submonoidEnd.DegMatrixCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (subfieldInvFun N z) :=
  submoduleInProof_52 p _ _

theorem matrixBound_18 (z : OnePoint (ZMod p) → M.F) (u : M.F) :
    ∑ w ∈ N, conePairing (z w) u ≤ conePairing (submonoidEnd.coeffEqSupport _ u) (subfieldInvFun N z) := by
  have H := (submonoidEnd_4 N z).le (submonoidEnd.coeffEqSupport _ u) (by simp [submonoidEnd.MatrixSubmonoidEndCondition, submonoidEnd.matrixEqZero_9])
  rw [submonoidEnd.matrixIdentity_49, Finset.sum_map] at H
  simpa only [OnePointMeasurableRealToNNRealTheory.invFunEqU] using H

theorem matrixLeSubmonoidEnd_2 (z r : OnePoint (ZMod p) → M.F) :
    radius (subfieldInvFun N z) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, conePairing (z w) (r v) ≤
      submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂
        r (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (subfieldInvFun N z) := by
  have e := (submonoidEnd_4 N z).eq
  unfold submonoidEnd.TotalDegreeTopCondition at e ⊢
  rw [Finset.sum_map] at e ⊢
  simp only [OnePointMeasurableRealToNNRealTheory.invFunEqU] at e ⊢
  have key : ∀ v ∈ N, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (z v) (subfieldInvFun N z) + ∑ w ∈ N, conePairing (z w) (r v) ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (z v ⊞₂ r v) (subfieldInvFun N z) := fun v _ =>
    (add_le_add (le_refl _) (matrixBound_18 N z (r v))).trans (submonoidEnd.addBound_8 _ _ _ _)
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib] at hs
  linarith

theorem matrixBound_53 (z r : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) :
    radius (fibZMod p N z s) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, conePairing (z w) (r v) ≤ conePairing (fibZMod p N z s) (fibZMod p N (fun v => z v ⊞₂ r v) s) := by
  have h1 := matrixLeSubmonoidEnd_2 N z r
  have h2 : submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂
      r (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (subfieldInvFun N z) ≤ conePairing (subfieldInvFun N z) (subfieldInvFun N fun v => z v ⊞₂ r v) :=
    (submonoidEnd_4 N fun v => z v ⊞₂ r v).le (subfieldInvFun N z) (submonoidEnd_4 N z).fin
  have h3 := submonoidEnd.matrixBound_5 (subfieldInvFun N z) (subfieldInvFun N fun v => z v ⊞₂ r v) (onePointEmbedding (K := PrimeFieldClosure p) p s)
  rw [subfieldSubmoduleIdentity, subfieldSubmoduleIdentity] at h3
  have h4 : radius (fibZMod p N z s) = radius (subfieldInvFun N z) := by rw [← subfieldSubmoduleIdentity N z s, submonoidEnd.matrixIdentityMatrixEq]
  rw [h4]
  linarith

theorem matrixBound_45 (z z' : OnePoint (ZMod p) → M.F) :
    ∑ v ∈ N, ∑ w ∈ N, conePairing (z v) (z' w) ≤ conePairing (subfieldInvFun N z) (subfieldInvFun N z') := by
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) :=
    Infinite.of_injective (fun x : PrimeFieldClosure p => (x : OnePoint (PrimeFieldClosure p))) OnePoint.coe_injective
  have hptImpl : ∀ s : OnePoint (PrimeFieldClosure p), ∑ v ∈ N, ∑ w ∈ N, conePairing (z v) (z' w) ≤
      conePairing ((subfieldInvFun N z).ringHomBound s) ((subfieldInvFun N z').ringHomBound s) := by
    intro s
    simp only [subfieldInvFun, submoduleIdentity_2]
    refine le_trans ?_ (matrixBound_6 p _ _ s _)
    rw [Finset.sum_map]
    refine Finset.sum_le_sum fun v _ => ?_
    simp only [OnePointMeasurableRealToNNRealTheory.invFunEqU]
    have h := matrixBound_6 p (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => z' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) s (z v)
    rw [Finset.sum_map] at h
    simp only [OnePointMeasurableRealToNNRealTheory.invFunEqU] at h
    rw [Finset.sum_congr rfl fun w _ => matrixIdentity (z v) (z' w), matrixIdentity (z v)]
    exact h
  exact ge_of_tendsto (submonoidEnd.tendstoGtMatrix _ _) (Filter.Eventually.of_forall hptImpl)

private theorem valueEqZero_123 (s : OnePoint (PrimeFieldClosure p)) : (0 : MonotoneCharZeroCondition p M).ringHomBound s = 0 := by
  simpa using submonoidEnd.matrixMatrixIdentityEq (0 : MonotoneCharZeroCondition p M) s 0

private theorem foldrIdentity_13 {ι : Type} (t : Finset ι) (ξ : ι → MonotoneCharZeroCondition p M) (s : OnePoint (PrimeFieldClosure p)) {𝒦 : Set M.F}
    (spanInProof_19 : SmulBoxMatrixInfixlData 𝒦) (hK : ∀ i ∈ t, (ξ i).ringHomBound s ∈ 𝒦)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → conePairing ((ξ i).ringHomBound s) ((ξ j).ringHomBound s) ≤ conePairing (ξ i) (ξ j)) :
    ∀ l : List ι, l.Nodup → (∀ i ∈ l, i ∈ t) →
      ((l.map ξ).foldr (· ⊞₂ ·) 0).ringHomBound s = (l.map fun i => (ξ i).ringHomBound s).foldr (· ⊞₂ ·) 0
  | [], _, _ => by simpa using valueEqZero_123 s
  | a :: l, hnd, hl => by
    have ha : a ∈ t := hl a (by simp)
    have hl' : ∀ i ∈ l, i ∈ t := fun i hi => hl i (by simp [hi])
    have ih := foldrIdentity_13 t ξ s spanInProof_19 hK h l (List.nodup_cons.1 hnd).2 hl'
    have hna : a ∉ l := (List.nodup_cons.1 hnd).1
    simp only [List.map_cons, List.foldr_cons]
    rw [submonoidEnd.antisymmMatrixBoundEq_2 _ _ _ ?_, ih]
    rw [ih]
    have hmem : ∀ y ∈ l.map (fun i => (ξ i).ringHomBound s), y ∈ 𝒦 := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact hK i (hl' i hi)
    rw [(foldrEqMatrix spanInProof_19 (hK a ha) _ hmem).2, List.map_map]
    refine le_trans ?_ (matrixBound_41 (ξ a) (l.map ξ))
    rw [List.map_map]
    refine List.sum_le_sum fun i hi => ?_
    exact h a ha i (hl' i hi) fun e => hna (by rw [e]; exact hi)

theorem spanIdentity_71 {ι : Type} (t : Finset ι) (ξ : ι → MonotoneCharZeroCondition p M) (s : OnePoint (PrimeFieldClosure p))
    (hflatImpl : ∃ 𝒦 : Set M.F, SmulBoxMatrixInfixlData 𝒦 ∧ ∀ i ∈ t, (ξ i).ringHomBound s ∈ 𝒦)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → conePairing ((ξ i).ringHomBound s) ((ξ j).ringHomBound s) ≤ conePairing (ξ i) (ξ j)) :
    (boxSum t ξ).ringHomBound s = boxSum t fun i => (ξ i).ringHomBound s := by
  obtain ⟨𝒦, spanInProof_19, hK⟩ := hflatImpl
  exact foldrIdentity_13 t ξ s spanInProof_19 hK h t.toList t.nodup_toList fun i hi => Finset.mem_toList.1 hi

private theorem foldrLeSubmonoidEnd {ι : Type} (ξ : ι → MonotoneCharZeroCondition p M) (N' : Finset (OnePoint (PrimeFieldClosure p))) (z : OnePoint (PrimeFieldClosure p) → M.F) :
    ∀ l : List ι, (∀ i ∈ l, (ξ i).MatrixSubmonoidEndCondition) →
      ((l.map ξ).foldr (· ⊞₂ ·) 0).MatrixSubmonoidEndCondition ∧
        (l.map fun i => submonoidEnd.TotalDegreeTopCondition N' z (ξ i)).sum ≤ submonoidEnd.TotalDegreeTopCondition N' z ((l.map ξ).foldr (· ⊞₂ ·) 0)
  | [], _ => by
    have h0 : (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (0 : M.F)).MatrixSubmonoidEndCondition := by simp [submonoidEnd.MatrixSubmonoidEndCondition, submonoidEnd.matrixEqZero_9]
    have hf : (0 : MonotoneCharZeroCondition p M).MatrixSubmonoidEndCondition := by simpa using submonoidEnd.MatrixSubmonoidEndCondition.smul h0 0
    refine ⟨hf, ?_⟩
    have hd := submonoidEnd.mulIdentity_38 N' z 0 (0 : MonotoneCharZeroCondition p M)
    simp only [RadialMetricAction.valueEqZero_3, NNReal.coe_zero, zero_mul] at hd
    simp only [List.map_nil, List.foldr_nil, List.sum_nil]
    exact le_of_eq hd.symm
  | a :: l, hl => by
    obtain ⟨hf, hd⟩ := foldrLeSubmonoidEnd ξ N' z l fun i hi => hl i (by simp [hi])
    have ha : (ξ a).MatrixSubmonoidEndCondition := hl a (by simp)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨submonoidEnd.MatrixSubmonoidEndCondition.box ha hf, (add_le_add (le_refl _) hd).trans (submonoidEnd.addBound_18 N' z ha hf)⟩

theorem spanLeSubmonoidEnd {ι : Type} (t : Finset ι) (ξ : ι → MonotoneCharZeroCondition p M) (hfin : ∀ i ∈ t, (ξ i).MatrixSubmonoidEndCondition)
    (N' : Finset (OnePoint (PrimeFieldClosure p))) (z : OnePoint (PrimeFieldClosure p) → M.F) :
    (boxSum t ξ).MatrixSubmonoidEndCondition ∧ ∑ i ∈ t, submonoidEnd.TotalDegreeTopCondition N' z (ξ i) ≤ submonoidEnd.TotalDegreeTopCondition N' z (boxSum t ξ) := by
  obtain ⟨hf, hd⟩ := foldrLeSubmonoidEnd ξ N' z t.toList fun i hi => hfin i (Finset.mem_toList.1 hi)
  refine ⟨hf, ?_⟩
  rw [← Finset.sum_map_toList]
  exact hd

theorem cardIdentity_52 {z : OnePoint (ZMod p) → M.F} {V : M.F} (s : OnePoint (ZMod p))
    (hV : conePairing V (fibZMod p N z s) ≤ ∑ v ∈ N, conePairing V (z v)) :
    fibZMod p N (fun v => z v ⊞₂ V) s = fibZMod p N z s ⊞₂ (N.card : ℝ≥0) • V := by
  set k : ℝ≥0 := (N.card : ℝ≥0) with hk
  obtain ⟨N', d, V', hd, hbot⟩ := existsSubfieldOnePoint (p := p) V
  have e1 := hbot N z s hV
  have u1 : radius (fibZMod p N (fun v => z v ⊞₂ V) s) ≤ radius (fibZMod p N (fun v => d.mapFiltration (z v ⊞₂ V)) s) :=
    smulContLe p _ _ _ d _
  have hfil : ∀ v, d.mapFiltration (z v ⊞₂ V) = d.mapFiltration (z v) ⊞₂ (1 : ℝ≥0) • d.mapFiltration V := fun v => by
    simpa using hd.matrixIdentityLowIdentityEq (z v) 1
  have primrecGtUnpair : fibZMod p N (fun v => d.mapFiltration (z v ⊞₂ V)) s = fibZMod p N (fun v => d.mapFiltration (z v)) s ⊞₂ k • d.mapFiltration V := by
    simp only [hfil]
    have hk' := sumIdentity_6 p (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => d.mapFiltration (z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)))
      (onePointEmbedding (K := PrimeFieldClosure p) p s) hd.topInProof (fun v _ => hd.comapBound _) (fun _ => 1)
    simp only [Finset.sum_const, Finset.card_map, nsmul_eq_mul, mul_one] at hk'
    exact hk'
  have wittVector : radius (fibZMod p N (fun v => d.mapFiltration (z v)) s ⊞₂ k • d.mapFiltration V) = radius (fibZMod p N z s ⊞₂ k • V) := by
    rw [← e1, ← hd.matrixIdentityLowIdentityEq, d.matrixIdentityEq_3]
  have hupImpl : radius (fibZMod p N (fun v => z v ⊞₂ V) s) ≤ radius (fibZMod p N z s ⊞₂ k • V) := by
    rw [← wittVector, ← primrecGtUnpair]
    exact u1
  have t1 := matrixBound_53 N z (fun _ => V) s
  simp only [Finset.sum_const, nsmul_eq_mul] at t1
  have t2 := matrixBound_194 N (fun v => z v ⊞₂ V) s V
  have t3Impl : ∀ v ∈ N, conePairing V (z v) + radius V ^ 2 ≤ conePairing (z v ⊞₂ V) V := fun v _ => by
    rw [matrixIdentity (z v ⊞₂ V), ← matrixEqPow V]
    exact matrixBound V (z v) V
  have univPiFinset := Finset.sum_le_sum t3Impl
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at univPiFinset
  have hsq : radius (fibZMod p N z s ⊞₂ k • V) ^ 2 =
      radius (fibZMod p N z s) ^ 2 + (k : ℝ) ^ 2 * radius V ^ 2 + 2 * (k * conePairing V (fibZMod p N z s)) := by
    rw [powEqMatrix, valuationIdentity_3, matrixIdentity_2, matrixIdentity]
    ring
  have hsym : ∑ w ∈ N, conePairing (z w) V = ∑ w ∈ N, conePairing V (z w) := Finset.sum_congr rfl fun w _ => matrixIdentity _ _
  have hk0Impl : (0 : ℝ) ≤ k := k.2
  refine wIdentity hupImpl ?_
  rw [hsq, matrixIdentity_2, matrixIdentity (fibZMod p N (fun v => z v ⊞₂ V) s) (fibZMod p N z s)]
  rw [hsym] at t1
  have : (k : ℝ) = N.card := by simp [hk]
  rw [this] at hsq ⊢ hk0Impl
  nlinarith [mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 2 * N.card),
    mul_le_mul_of_nonneg_left (univPiFinset.trans t2) (by positivity : (0 : ℝ) ≤ N.card)]

variable {W : ResidueGaussianGeometry p} [W.IsDense]

theorem cardIdentity_30 {Γ Δ : Type} {Z₁ : MixedSampleSpace → Γ} {Z₂ : MixedSampleSpace → Δ} (hi : Indep Z₁ Z₂) {x : W.M.F} (hx : IsPolarToInvariants x)
    (hx₁ : IsFixedByStabilizer Z₁ x) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedByStabilizer Z₂ (y v)) (s : OnePoint (ZMod p)) :
    fibZMod p N (fun v => x ⊞₂ y v) s = (N.card : ℝ≥0) • x ⊞₂ fibZMod p N y s := by
  have hfix : IsFixedByStabilizer Z₂ (fibZMod p N y s) := by
    refine IncludeFinTwoArrowEquivTheory.submoduleMatrix_32 (fun v hvImpl => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvImpl
    simpa only [OnePointMeasurableRealToNNRealTheory.invFunEqU] using hy w hw
  have h0 : conePairing x (fibZMod p N y s) = 0 := matrixEqZero_3 hi hx hx₁ hfix
  have hV : conePairing x (fibZMod p N y s) ≤ ∑ v ∈ N, conePairing x (y v) := by
    rw [h0, Finset.sum_eq_zero fun v hvImpl => matrixEqZero_3 hi hx hx₁ (hy v hvImpl)]
  have e := cardIdentity_52 N s hV
  rw [boxMidIdentityEq] at e
  simpa only [boxMidIdentityEq x] using e

end ZeroFreeHalfPlane.Cone
