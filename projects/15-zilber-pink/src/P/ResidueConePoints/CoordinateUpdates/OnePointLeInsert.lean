module

public import P.ResidueConePoints.CoordinateUpdates.MatrixCard
public import P.LogMeasureWeights.ConePointAverages.RangeMeasurePrime
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.LogMeasureWeights.ConePointAverages.ToNNReal
import P.GaloisReductionEstimates.LiftingModels.Surjective
import P.GaloisReductionEstimates.RationalBoxSums.IInfCongrConeEq
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction BinaryForms ZeroFreeHalfPlane.Cone

open Classical in
private theorem lastIdentity_2 {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) {v : OnePoint (ZMod p)} (hvImpl : v ∉ N) (u : M.F) (r : OnePoint (ZMod p)) :
    radius (fibZMod p N z r) ^ 2 + 2 * submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) u (subfieldInvFun N z) ≤
      radius (fibZMod p (insert v N) (Function.update z v u) r) ^ 2 := by
  have H := submonoidEnd_4 N z
  have H' := submonoidEnd_4 (insert v N) (Function.update z v u)
  have hs := H'.powLeDist H.fin
  have hsum : ∑ w ∈ insert v N, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p w) (Function.update z v u w) (subfieldInvFun N z) =
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) u (subfieldInvFun N z) + ∑ w ∈ N, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p w) (z w) (subfieldInvFun N z) := by
    have hrestImpl : ∑ w ∈ N, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p w) (Function.update z v u w) (subfieldInvFun N z) =
        ∑ w ∈ N, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p w) (z w) (subfieldInvFun N z) :=
      Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hvImpl)]
    rw [Finset.sum_insert hvImpl, Function.update_self, hrestImpl]
  have he := H.eq
  unfold submonoidEnd.TotalDegreeTopCondition at hs he
  rw [Finset.sum_map] at hs he
  simp only [OnePointMeasurableRealToNNRealTheory.invFunEqU] at hs he
  rw [hsum] at hs
  have h1 : radius (fibZMod p N z r) = radius (subfieldInvFun N z) := by rw [← subfieldSubmoduleIdentity N z r, submonoidEnd.matrixIdentityMatrixEq]
  have h2 : radius (fibZMod p (insert v N) (Function.update z v u) r) =
      radius (subfieldInvFun (insert v N) (Function.update z v u)) := by
    rw [← subfieldSubmoduleIdentity _ _ r, submonoidEnd.matrixIdentityMatrixEq]
  rw [h1, h2]
  nlinarith [sq_nonneg (dist (subfieldInvFun N z) (subfieldInvFun (insert v N) (Function.update z v u)))]

private theorem sumMapSumEqZeroEq {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p)))
    {z z' : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ N, z v = z' v) : subfieldInvFun N z = subfieldInvFun N z' := by
  have hd := (submonoidEnd_4 N z).filterLeDist (submonoidEnd_4 N z')
  rw [Finset.sum_map] at hd
  simp only [OnePointMeasurableRealToNNRealTheory.invFunEqU] at hd
  rw [Finset.sum_eq_zero fun v hvImpl => by rw [h v hvImpl, dist_self]] at hd
  exact dist_le_zero.1 hd

private theorem zModToFunGt {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω) {i j : σ} (hij : i ≠ j) (c : ZMod (p ^ n)) :
    IsUniformLocal fun ω α => submoduleZMod_3 E i j c α ω := by
  let g : (σ → ZMod (p ^ n)) →+ (σ → ZMod (p ^ n)) :=
    { toFun := fun y => Function.update y i (y i + c * y j)
      map_zero' := by
        funext α
        by_cases h : α = i <;> simp [h]
      map_add' := fun y y' => by
        funext α
        by_cases h : α = i <;> (simp [h]; try ring) }
  have hg : Function.Surjective g := fun y => ⟨Function.update y i (y i - c * y j), by
    funext α
    by_cases h : α = i
    · subst h
      simp [g, Function.update_of_ne hij.symm]
    · simp [g, Function.update_of_ne h]⟩
  have h := hE.comp (cardEqFintypeCardCardSubtype g hg)
  convert h using 1
  funext ω α
  by_cases h' : α = i
  · subst h'
    simp [submoduleZMod_3, g]
  · simp [submoduleZMod_3, g, Function.update_of_ne h']

private theorem evalAddMonoidHomZMod_3 {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω) {i j : σ} (hij : i ≠ j) :
    IsUniformLocal (pairVariables (E i) (E j)) :=
  hE.comp (cardEqFintypeCardCardSubtype ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) i).prod
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) j)) fun q =>
      ⟨Function.update (fun _ => q.2) i q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hij.symm])⟩)

private theorem onePointIdentity_18 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {i j : σ}
    {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, MeasurableCondition n (b α)) (hij : i ≠ j) {E : σ → MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal fun ω α => E α ω) (x : ZMod p) :
    onePoint_5 (coneSubmoduleZMod S n b E i j) (x : OnePoint (ZMod p)) =
      labSpanRange S n (b i) (b j) (E i) (E j) (x : OnePoint (ZMod p)) ⊞₂
        lNeCard S n (fun α : {α // ¬(α = i ∨ α = j)} => b α.1) (fun ω α => E α.1 ω) := by
  set c : ZMod (p ^ n) := ((x.val : ℤ) : ZMod (p ^ n)) with hc
  have hF := zModToFunGt hE hij c
  obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := S.matrixEqZero_5 (E := fun α ω => submoduleZMod_3 E i j c α ω) hF
  set u : σ → W.M.F := fun α => spanRange S n (b α) fun ω => submoduleZMod_3 E i j c α ω with starProjectionInProof
  have hu : ∀ α, u α ∈ ℒ := fun α => hmem α _ (coneSpanRange S (hb α))
  let P : σ → Prop := fun α => ¬(α = i ∨ α = j)
  have huniv : (Finset.univ : Finset σ) =
      insert i (insert j ((Finset.univ : Finset {α // P α}).map (Function.Embedding.subtype P))) := by
    ext α
    by_cases h1 : α = i <;> by_cases h2 : α = j <;> simp [P, h1, h2]
  have hj : j ∉ (Finset.univ : Finset {α // P α}).map (Function.Embedding.subtype P) := by simp [P]
  have hi : i ∉ insert j ((Finset.univ : Finset {α // P α}).map (Function.Embedding.subtype P)) := by
    simp [P, hij]
  have hlab : onePoint_5 (coneSubmoduleZMod S n b E i j) (x : OnePoint (ZMod p)) = boxSum Finset.univ u := rfl
  have hui : u i = spanRange S n (b i) (onePointZMod (E i) (E j) (x : OnePoint (ZMod p))) := by
    have : (fun ω => submoduleZMod_3 E i j c i ω) = onePointZMod (E i) (E j) (x : OnePoint (ZMod p)) := by
      funext ω
      simp [submoduleZMod_3, onePointZMod, c]
    simp only [u, this]
  have hujImpl : u j = spanRange S n (b j) (E j) := by
    simp only [u, submoduleZMod_3, Function.update_of_ne hij.symm]
  have valueNeZero_14 : (fun a : {α // P α} => u ((Function.Embedding.subtype P) a)) = fun a : {α // P α} => spanRange S n (b a.1) fun ω => E a.1 ω := by
    funext a
    have ha : a.1 ≠ i := fun h => a.2 (Or.inl h)
    simp only [Function.Embedding.subtype_apply, u, submoduleZMod_3, Function.update_of_ne ha]
  rw [hlab, huniv, spanIdentity_4 coneInProof_45 hi (fun α _ => hu α), spanIdentity_4 coneInProof_45 hj (fun α _ => hu α),
    coneInProof_45.spanIdentity_7 _ (fun α _ => hu _), ← coneInProof_45.elimInProof (hu i) (hu j) (coneInProof_45.spanMembership fun α _ => hu _), valueNeZero_14, hui, hujImpl]
  rfl


variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D)
  {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (i j : σ)
  (b : σ → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

open Classical in
theorem onePointLeInsert (hW : IooCondition) (hij : i ≠ j) (hb : ∀ α, MeasurableCondition n (b α))
    (hint : ∀ m, ∀ μ ∈ windowRange p, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hd : ∀ m, ∀ μ ∈ windowRange p, b i m μ = b j m μ ∨
      (2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ))
    (hOnePointNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (E : σ → MixedSampleSpace → ZMod (p ^ n)) (hE : IsUniformLocal fun ω α => E α ω)
    {v : OnePoint (ZMod p)} (hvImpl : v ∉ N) {L L' : MixedSampleSpace → ZMod (p ^ n)} (hF : MatrixCondition_2 (E i) (E j) v L L')
    {Δ' : Type} {Z' : MixedSampleSpace → Δ'} (hZ' : Indep L Z') (A : Finset σ) (coeffInProof_62 : i ∉ A) (hJNotMemA : j ∉ A)
    (hA : ∀ α ∈ A, ∃ (Δ : Type) (submoduleInProof_685 : MixedSampleSpace → Δ), Indep (E α) submoduleInProof_685 ∧ IsDeterminedBy (pairVariables L Z') (pairVariables (E α) submoduleInProof_685) ∧
      IsDeterminedBy (pairVariables (E α) submoduleInProof_685) (pairVariables L Z'))
    (t : ℝ≥0) (r : OnePoint (ZMod p)) :
    radius (fibZMod p N (onePoint_5 (coneSubmoduleZMod S n b E i j)) r) ^ 2 +
            2 * (t * eNNRealLeMetric p n (coneInProof_7 N (fun _ => b i) fun _ => b j) +
              ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N ((fun _ => b i) - fun _ => b j) m))
                (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t μ.toNNReal) +
              N.card * t * ∑ α ∈ A, eNNRealLeMetric p n (b α) -
              3 * t * rangeMeasurePrime p n N (fun _ => b i) (fun _ => b j) / (N.card - 2)) ≤
      radius (fibZMod p (insert v N) (Function.update (onePoint_5 (coneSubmoduleZMod S n b E i j)) v
        (t • entropyFiltration W (pairVariables L Z'))) r) ^ 2 := by
  classical
  set P : σ → Prop := fun α => ¬(α = i ∨ α = j) with hP
  set AevalMatrixCondition : MixedSampleSpace → {α // P α} → ZMod (p ^ n) := fun ω α => E α.1 ω with hInrEqElim
  set y₀ : W.M.F := lNeCard S n (fun α : {α // P α} => b α.1) AevalMatrixCondition with fderivInProof_26
  have hMulEqBy_16 : IsUniformLocal (pairVariables (E i) (E j)) := evalAddMonoidHomZMod_3 hE hij
  have hZu : IsUniformLocal AevalMatrixCondition := (zModGt_3 hE fun α => α = i ∨ α = j).snd
  have hind : Indep (pairVariables (E i) (E j)) AevalMatrixCondition := by
    refine indepGt_3 hE (fun α => α = i ∨ α = j) (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [pairVariables, h i (Or.inl rfl), h j (Or.inr rfl)]
    · funext a
      exact h a.1 a.2
  have finiteIndexInProof_16 : ∀ α : {α // P α}, MeasurableCondition n (b α.1) := fun α => hb α.1
  have hy₀ : IsPolarToInvariants y₀ ∧ IsFixedByStabilizer AevalMatrixCondition y₀ := ⟨(spanIdentityEqv S finiteIndexInProof_16).isCentered AevalMatrixCondition hZu, submoduleMatrix_15 S finiteIndexInProof_16 hZu⟩
  have realInProof_64 := (cardIdentity_15 (N := N) hW (hb i) (hb j) hint hk hd).1
  have hC := rangeLeSubmonoidEnd S (a := fun _ => b i) (c := fun _ => b j) hW (fun _ => hb i) (fun _ => hb j)
    (fun _ => hint) realInProof_64 hk hMulEqBy_16 hind hy₀ hvImpl hF t hZ'
  have hPolynomialMembership : coneInProof_20 S n N (fun _ => b i) (fun _ => b j) y₀ (E i) (E j) =
      subfieldInvFun N (onePoint_5 (coneSubmoduleZMod S n b E i j)) := by
    refine sumMapSumEqZeroEq N fun w hw => ?_
    induction w using OnePoint.rec with
    | infty => exact absurd hw hOnePointNotMemN
    | coe x => exact (onePointIdentity_18 S hb hij hE x).symm
  have hSphereMembership := lastIdentity_2 N (onePoint_5 (coneSubmoduleZMod S n b E i j)) hvImpl (t • entropyFiltration W (pairVariables L Z')) r
  have hip : ∑ α ∈ A, eNNRealLeMetric p n (b α) ≤ conePairing (entropyFiltration W (pairVariables L Z')) y₀ := by
    have hLogDerivIdealSheafIterateLePow : Loc (pairVariables L Z') := Loc.evalEqZero hZ'.1 hZ'.2.1
    have hMatrixNonneg_4 : SubmoduleMatrixSubmoduleSize (entropyFiltration W (pairVariables L Z')) := (submoduleMatrix_3 hLogDerivIdealSheafIterateLePow).impMono hLogDerivIdealSheafIterateLePow
    have hHyx : ∀ α, IsUniformLocal (E α) := fun α => ((iffCardSubmoduleIndep (E := E)).1 hE).1 α
    set g : {α // P α} → ℝ := fun a => conePairing (entropyFiltration W (pairVariables L Z')) (spanRange S n (b a.1) fun ω => E a.1 ω) with hg
    have hg0 : ∀ a, 0 ≤ g a := fun a => by
      simp only [hg]
      rw [matrixIdentity]
      exact valuePos_11 S (hb a.1) (hHyx a.1) hMatrixNonneg_4
    have hgA : ∀ a : {α // P α}, a.1 ∈ A → g a = eNNRealLeMetric p n (b a.1) := by
      intro a ha
      obtain ⟨Δ, submoduleInProof_685, hOnePoint_15, h1, h2⟩ := hA a.1 ha
      simp only [hg]
      rw [leAntisymmSetoidBoundEq h1 h2]
      exact matrixIdentity_72 S (hb a.1) (hHyx a.1) hOnePoint_15
    have hsub : ∑ α ∈ A, eNNRealLeMetric p n (b α) = ∑ a ∈ A.subtype P, g a := by
      rw [Finset.sum_congr rfl fun a ha => hgA a (Finset.mem_subtype.1 ha),
        Finset.sum_subtype_eq_sum_filter (fun α => eNNRealLeMetric p n (b α)),
        Finset.filter_true_of_mem fun α hα => ?_]
      rintro (h | h)
      · exact coeffInProof_62 (h ▸ hα)
      · exact hJNotMemA (h ▸ hα)
    rw [hsub]
    refine (Finset.sum_le_univ_sum_of_nonneg hg0).trans ?_
    exact matrixBound_2 _ Finset.univ _
  rw [hPolynomialMembership] at hC
  have hk0Impl : (0 : ℝ) ≤ N.card * t := by positivity
  have := mul_le_mul_of_nonneg_left hip hk0Impl
  linarith

end ZeroFreeHalfPlane
