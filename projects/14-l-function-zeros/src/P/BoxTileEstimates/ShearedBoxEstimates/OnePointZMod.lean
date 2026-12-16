module

public import P.BoxTileEstimates.ShearedBoxEstimates.ExistsNeZeroSubmodule2
public import P.BoxTileEstimates.ShearedBoxEstimates.CardLeMatrix2
public import P.BoxTileEstimates.ShearedBoxEstimates.InsertLeMatrix
public import P.ResidueGeometry.SplittingSteps.PowLeMatrix
public import P.BoxTileEstimates.ShearedBoxEstimates.ZModNeSubmodule
public import P.BoxTileEstimates.ShearedBoxEstimates.InjectiveNeZMod
public import P.BoxTileEstimates.ShearedBoxEstimates.PowBound2
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.CardInsertEqIteEiTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.WiExistsFinSuccTheory ArtinLSeries.BoxTileEstimates.SubmoduleSystemSubCondition ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory

open Classical in
def onePointZMod_12 (P : Nat.Primes) {k : ℕ} (ν : Fin k → ℤ) : Finset (OnePoint (ZMod (P : ℕ))) :=
  Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))

open ZeroFreeHalfPlane.Cone in
open Classical in
theorem cardInProof_106 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ]
    [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ) (st : σ → ℕ → ℝ → ℝ≥0)
    (hst : ∀ α, MeasurableCondition sc.n (st α)) (hle : ∀ α j μ, st α j μ ≤ 1) (hplImpl : ArtinLSeriesCondition_5 e st)
    (lo hi : ℝ) (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ) (hhi : hi ≤ 19 / 10 * lo) (hlh : lo ≤ hi)
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (realInProof_65 : (σ' : ℝ) ≤ lo)
    (P : Nat.Primes) (naturalInProof_35 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime]
    (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n)) (hE : IsUniformLocal fun o α => E α o)
    {k : ℕ} (hk : 3 ≤ k) (ν : Fin k → ℤ) (hinj : Function.Injective fun v => (ν v : ZMod P))
    (s : ℤ) (zMod_271 : ∀ v, (ν v : ZMod P) ≠ (s : ZMod P))
    (x : Fin k → w.A.M.F) (xiImpl y : w.A.M.F) {δ₁ η subringInProof_16 : ℝ} (hδ₁ : 0 ≤ δ₁)
    (hx : ∀ v : Fin k, ∃ euImpl : (w.core P).W'.M.F, SubmoduleMatrixSubmoduleSize euImpl ∧
      dist (w.A.reduceFiltration P (x v)) ((w.core P).evalEqZero_2 (boxSum Finset.univ (Sum.elim
        (fun π => labSpanRange (w.sys P naturalInProof_35) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => spanRange (w.sys P naturalInProof_35) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ euImpl)) ≤ δ₁)
    (hxi : ∃ condInr : (w.core P).W'.M.F, SubmoduleMatrixSubmoduleSize condInr ∧
      dist (w.A.reduceFiltration P xiImpl) ((w.core P).evalEqZero_2 (boxSum Finset.univ (Sum.elim
        (fun π => spanRange (w.sys P naturalInProof_35) sc.n (coneInProof_2 sc.n fun _ => 1) (E (e.lo π)))
        (fun i => spanRange (w.sys P naturalInProof_35) sc.n (coneInProof_2 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ condInr)) ≤ δ₁)
    (hy : dist (w.A.reduceFiltration P y) ((w.core P).evalEqZero_2 (boxSum Finset.univ (Sum.elim
        (fun π => labSpanRange (w.sys P naturalInProof_35) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          (((s : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => spanRange (w.sys P naturalInProof_35) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ δ₁)
    (D : BinaryForms.Data w.A.M (k + 1)) (insertOnePoint : ∀ u, radius (D.z u) ≤ subringInProof_16)
    (hDz : ∀ u : Fin k, dist (D.z u.castSucc) (σ' • x u) ≤ η)
    (hDi : dist (D.z (Fin.last k)) (hi.toNNReal • xiImpl) ≤ η)
    (hp : 16 * (sc.n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (realInProof_45 : 8 * √(sc.n : ℝ) * ((k + 1) * (subringInProof_16 + η + ((σ' : ℝ) + hi) * δ₁)) ≤ (P : ℕ))
    (z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F) (hz : ∀ v, z (onePoint_8 P ν v) = w.A.reduceFiltration P (D.z v.castSucc))
    (hzi : z OnePoint.infty = w.A.reduceFiltration P (D.z (Fin.last k))) :
    k * σ' * rangeIoi_4 sc.n st + hi * rangeIoiInr_2 e sc.n st - 2 * Fintype.card Pl -
        ((k + 1) * (η + ((σ' : ℝ) + hi) * δ₁) * radius y + δ₁ * ((k + 1) * (subringInProof_16 + η + ((σ' : ℝ) + hi) * δ₁))) ≤
      conePairing (frobeniusLimit (P : ℕ) (insert OnePoint.infty (Finset.univ.image (onePoint_8 P ν))) z
        ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) (w.A.reduceFiltration P y) := by
  have hEquivMapDomain : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hHiNonneg : (0 : ℝ) ≤ hi := by linarith
  have hToNNRealEqCoeToNNReal_3 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ hHiNonneg
  have hι : Function.Injective fun u : Fin k => (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a b h => hinj (OnePoint.coe_injective h)
  have hNcard : (onePointZMod_12 P ν).card = k := by
    rw [onePointZMod_12, Finset.card_image_of_injective _ hι, Finset.card_univ, Fintype.card_fin]
  have hOnePointNotMemN : OnePoint.infty ∉ onePointZMod_12 P ν := by
    intro h
    rw [onePointZMod_12, Finset.mem_image] at h
    obtain ⟨v, -, hvImpl⟩ := h
    exact OnePoint.coe_ne_infty _ hvImpl
  choose euImpl heuImpl using hx
  obtain ⟨condInr, heiImpl⟩ := hxi
  obtain ⟨B, hB⟩ : ∃ B : Fin k → (w.core P).W'.M.F, ∀ u, B u = boxSum Finset.univ (Sum.elim
      (fun π => labSpanRange (w.sys P naturalInProof_35) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
        ((((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
      (fun i => spanRange (w.sys P naturalInProof_35) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) := ⟨_, fun u => rfl⟩
  obtain ⟨valuationSubringTotalDegree, hBi⟩ : ∃ valuationSubringTotalDegree : (w.core P).W'.M.F, valuationSubringTotalDegree = boxSum Finset.univ (Sum.elim
      (fun π => spanRange (w.sys P naturalInProof_35) sc.n (coneInProof_2 sc.n fun _ => 1) (E (e.lo π)))
      (fun i => spanRange (w.sys P naturalInProof_35) sc.n (coneInProof_2 sc.n fun _ => 1) (E (e (Sum.inr i))))) := ⟨_, rfl⟩
  have hDistIdentity_28 : ∀ u, SubmoduleMatrixSubmoduleSize (euImpl u) ∧ dist (w.A.reduceFiltration P (x u)) ((w.core P).evalEqZero_2 (B u ⊞₂ euImpl u)) ≤ δ₁ := fun u => by
    rw [hB u]
    exact heuImpl u
  have hCondInrEqBy : SubmoduleMatrixSubmoduleSize condInr ∧ dist (w.A.reduceFiltration P xiImpl) ((w.core P).evalEqZero_2 (valuationSubringTotalDegree ⊞₂ condInr)) ≤ δ₁ := by
    rw [hBi]
    exact heiImpl
  obtain ⟨zc, hzcImpl, hOnePointZMod_3⟩ : ∃ zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F,
      (∀ u, zc ((((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) = σ' • (B u ⊞₂ euImpl u)) ∧
        zc OnePoint.infty = hi.toNNReal • (valuationSubringTotalDegree ⊞₂ condInr) := by
    refine ⟨fun v => if v = OnePoint.infty then hi.toNNReal • (valuationSubringTotalDegree ⊞₂ condInr) else
      Function.extend (fun u : Fin k => (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun u => σ' • (B u ⊞₂ euImpl u)) (fun _ => 0) v, fun u => ?_, ?_⟩
    · simp only [if_neg (OnePoint.coe_ne_infty _)]
      exact hι.extend_apply _ _ u
    · exact if_pos rfl
  have integerInProof_16 : ∀ v ∈ onePointZMod_12 P ν, ∃ hHyIdentity : (w.core P).W'.M.F, SubmoduleMatrixSubmoduleSize hHyIdentity ∧
      zc v = σ' • (boxSum Finset.univ (Sum.elim
        (fun π => labSpanRange (w.sys P naturalInProof_35) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => spanRange (w.sys P naturalInProof_35) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ hHyIdentity) := by
    intro v hvImpl
    rw [onePointZMod_12, Finset.mem_image] at hvImpl
    obtain ⟨u, -, rfl⟩ := hvImpl
    exact ⟨euImpl u, (heuImpl u).1, by rw [hzcImpl u, hB u]⟩
  have hzI : ∃ ei' : (w.core P).W'.M.F, SubmoduleMatrixSubmoduleSize ei' ∧
      zc OnePoint.infty = hi.toNNReal • (boxSum Finset.univ (Sum.elim
        (fun π => spanRange (w.sys P naturalInProof_35) sc.n (coneInProof_2 sc.n fun _ => 1) (E (e.lo π)))
        (fun i => spanRange (w.sys P naturalInProof_35) sc.n (coneInProof_2 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ ei') :=
    ⟨condInr, heiImpl.1, by rw [hOnePointZMod_3, hBi]⟩
  have hs' : (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ∉ insert OnePoint.infty (onePointZMod_12 P ν) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨OnePoint.coe_ne_infty _, ?_⟩
    rw [onePointZMod_12, Finset.mem_image]
    rintro ⟨v, -, hvImpl⟩
    exact zMod_271 v (OnePoint.coe_injective hvImpl)
  have sqrtLog_7 : ∀ (a : w.A.M.F) (b : (w.core P).W'.M.F), dist (w.A.reduceFiltration P a) ((w.core P).evalEqZero_2 b) ≤ δ₁ →
      radius b ≤ radius a + δ₁ := by
    intro a b hab
    rw [← (Core.isometryDistEqEq_2 (w.core P) b b).2, ← ArithmeticProofFramework.ArithmeticGaussianGeometry.resIdentity_3 P a]
    have h2 := dist_triangle ((w.core P).evalEqZero_2 b) (w.A.reduceFiltration P a) 0
    rw [dist_comm ((w.core P).evalEqZero_2 b) (w.A.reduceFiltration P a)] at h2
    show dist ((w.core P).evalEqZero_2 b) 0 ≤ dist (w.A.reduceFiltration P a) 0 + δ₁
    linarith
  have hnDImpl : ∀ (a b : w.A.M.F), radius a ≤ radius b + dist b a := by
    intro a b
    show dist a 0 ≤ dist b 0 + dist b a
    linarith [dist_triangle a b 0, dist_comm a b]
  have hSubringEqBy_21 : ∀ v ∈ insert OnePoint.infty (onePointZMod_12 P ν), radius (zc v) ≤ subringInProof_16 + η + ((σ' : ℝ) + hi) * δ₁ := by
    intro v hvImpl
    rw [Finset.mem_insert] at hvImpl
    rcases hvImpl with rfl | hvImpl
    · rw [hOnePointZMod_3, RadialMetricAction.valuationIdentity_3, hToNNRealEqCoeToNNReal_3]
      have h1 := sqrtLog_7 xiImpl _ hCondInrEqBy.2
      have h3 := hnDImpl (hi.toNNReal • xiImpl) (D.z (Fin.last k))
      rw [RadialMetricAction.valuationIdentity_3, hToNNRealEqCoeToNNReal_3] at h3
      have h4 := insertOnePoint (Fin.last k)
      have h5 : hi * radius (valuationSubringTotalDegree ⊞₂ condInr) ≤ hi * radius xiImpl + hi * δ₁ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left h1 hHiNonneg
      have h6Impl : 0 ≤ (σ' : ℝ) * δ₁ := by positivity
      have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
      linarith [hDi]
    · rw [onePointZMod_12, Finset.mem_image] at hvImpl
      obtain ⟨u, -, rfl⟩ := hvImpl
      rw [hzcImpl u, RadialMetricAction.valuationIdentity_3]
      have h1 := sqrtLog_7 (x u) _ (hDistIdentity_28 u).2
      have h3 := hnDImpl (σ' • x u) (D.z u.castSucc)
      rw [RadialMetricAction.valuationIdentity_3] at h3
      have h4 := insertOnePoint u.castSucc
      have h5 : (σ' : ℝ) * radius (B u ⊞₂ euImpl u) ≤ σ' * radius (x u) + σ' * δ₁ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg σ')
      have h6Impl : 0 ≤ hi * δ₁ := by positivity
      have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
      linarith [hDz u]
  have hwit := ArtinLSeries.BoxTileEstimates.MemOfIndicatorNeZeroMeasureTheory.cardLeMatrix_9 w sc e st hst hle hplImpl lo hi hsupp hs1 hhi hlh σ' hσ1 realInProof_65 P naturalInProof_35
    E hE (onePointZMod_12 P ν) hOnePointNotMemN (by rw [hNcard]; exact hk) zc integerInProof_16 hzI _ hs' hSubringEqBy_21 (by rw [hNcard]; exact hp)
    (by rw [hNcard]; exact realInProof_45)
  rw [hNcard] at hwit
  have hMinLeRightIdentity_3 : ∀ v, dist (z (onePoint_8 P ν v))
      ((w.core P).evalEqZero_2 (zc ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))) ≤
      η + ((σ' : ℝ) + hi) * δ₁ := by
    intro v
    rw [hz v, hzcImpl v, Core.isometryDistEqEq]
    have h1 := dist_triangle (w.A.reduceFiltration P (D.z v.castSucc)) (w.A.reduceFiltration P (σ' • x v))
      (σ' • (w.core P).evalEqZero_2 (B v ⊞₂ euImpl v))
    rw [ArithmeticProofFramework.ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity] at h1
    have h2 := w.distBound_9 P (D.z v.castSucc) (σ' • x v)
    rw [ArithmeticProofFramework.ArithmeticGaussianGeometry.resIdentity] at h2
    have h3 := mul_le_mul_of_nonneg_left (hDistIdentity_28 v).2 (NNReal.coe_nonneg σ')
    have h4 : 0 ≤ hi * δ₁ := by positivity
    have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
    linarith [hDz v]
  have hDistEqBy_29 : dist (z OnePoint.infty) ((w.core P).evalEqZero_2 (zc OnePoint.infty)) ≤ η + ((σ' : ℝ) + hi) * δ₁ := by
    rw [hzi, hOnePointZMod_3, Core.isometryDistEqEq]
    have h1 := dist_triangle (w.A.reduceFiltration P (D.z (Fin.last k))) (w.A.reduceFiltration P (hi.toNNReal • xiImpl))
      (hi.toNNReal • (w.core P).evalEqZero_2 (valuationSubringTotalDegree ⊞₂ condInr))
    rw [ArithmeticProofFramework.ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity, hToNNRealEqCoeToNNReal_3] at h1
    have h2 := w.distBound_9 P (D.z (Fin.last k)) (hi.toNNReal • xiImpl)
    rw [ArithmeticProofFramework.ArithmeticGaussianGeometry.resIdentity] at h2
    have h3 := mul_le_mul_of_nonneg_left hCondInrEqBy.2 hHiNonneg
    have h4 : 0 ≤ (σ' : ℝ) * δ₁ := by positivity
    have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
    linarith [hDi]
  have hfin := ArtinLSeries.BoxTileEstimates.IdealMvPolynomialCondition_35.insertLeMatrix w P ν s zc _ hwit z hMinLeRightIdentity_3 hDistEqBy_29 (w.A.reduceFiltration P y) hy
  rw [ArithmeticProofFramework.ArithmeticGaussianGeometry.resIdentity_3] at hfin
  have hsum : ∑ v ∈ insert OnePoint.infty (onePointZMod_12 P ν), radius (zc v) ≤
      (k + 1) * (subringInProof_16 + η + ((σ' : ℝ) + hi) * δ₁) := by
    calc ∑ v ∈ insert OnePoint.infty (onePointZMod_12 P ν), radius (zc v)
        ≤ ∑ _v ∈ insert OnePoint.infty (onePointZMod_12 P ν), (subringInProof_16 + η + ((σ' : ℝ) + hi) * δ₁) :=
          Finset.sum_le_sum hSubringEqBy_21
      _ = (k + 1) * (subringInProof_16 + η + ((σ' : ℝ) + hi) * δ₁) := by
          rw [Finset.sum_const, Finset.card_insert_eq_ite, if_neg hOnePointNotMemN, hNcard, nsmul_eq_mul]
          push_cast
          ring
  have hm := mul_le_mul_of_nonneg_left hsum hδ₁
  unfold onePointZMod_12 at hm
  linarith

open Classical in
theorem existsNeZeroInjective_3 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : BinaryForms.Data w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = zMod_9 (ν u)) →
      D.g (Fin.last k) = BinaryForms.toZeroMatrix OnePoint.infty →
    ∀ η subringInProof_16 : ℝ, 0 ≤ η → η ≤ 5 * ((σ' : ℝ) + hi) → subringInProof_16 ≤ 10 * ((σ' : ℝ) + hi) * sc.T → (∀ u, radius (D.z u) ≤ subringInProof_16) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z)) ≤ η) →
      dist (D.z (Fin.last k)) (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z) ⊞₂ hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B')) ≤ η →
    sc.ω.EvalGtNcardCondition (2 * (sc.T ^ c₁)⁻¹) fun P => Function.Injective (fun v => (ν v : ZMod P)) ∧
      (∀ v, (ν v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F, (∀ v, z (onePoint_8 P ν v) = w.A.reduceFiltration P (D.z v.castSucc)) →
        z OnePoint.infty = w.A.reduceFiltration P (D.z (Fin.last k)) →
        k * σ' * rangeIoi_4 sc.n st + hi * rangeIoiInr_2 e sc.n st - 2 * Fintype.card Pl -
            ((k + 1) * (η + ((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹) * radius ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o))) +
              (sc.T ^ c₁)⁻¹ * ((k + 1) * (subringInProof_16 + η + ((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹))) ≤
          conePairing (frobeniusLimit (P : ℕ) (insert OnePoint.infty (Finset.univ.image (onePoint_8 P ν))) z
            ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) (w.A.reduceFiltration P ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o)))) := by
  obtain ⟨algebraMapInProof, hL⟩ := ArtinLSeries.BoxTileEstimates.MulInvLeIffDenseTheory.existsNeZeroSubmodule_2 hS c₁
  refine ⟨algebraMapInProof + c₁ + 8, ?_⟩
  intro c hc w sc g invLeInv hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hsetImpl lo hi hsupp hhi hlh J k ν injectiveInProof_270 hk hkT
    realInProof_57 σ' hσ1 realInProof_65 hMulLeCard hΛ B' Z hBZ s realInProof_43 zMod_271 D hCastSuccIdentity lastCasesInProof_2 η subringInProof_16 hValueNonneg_21 hLe_61 hSubringEqBy_3 insertOnePoint hDz hDi
  have hT := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hIndepGt := sc.maxBound
  have hEquivMapDomain : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hOneLeLo : (1 : ℝ) ≤ lo := hEquivMapDomain.trans realInProof_65
  have hHiNonneg : (0 : ℝ) ≤ hi := by linarith
  have hTleImpl : ∀ x : ℝ, x ≤ sc.T ^ ((1 : ℝ) / 100) → x ≤ sc.T := fun x hx => by
    have := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rw [Real.rpow_one] at this
    linarith
  have hExpEqBy_9 : (k : ℝ) ≤ sc.T := hTleImpl _ hkT
  have hUX : IsUniformLocal fun o => zMod_2 (B' o) (Z o) := IsUniformLocal.comp hBZ boxGtZMod
  have hMulEqBy_162 : sc.T ≤ (σ' : ℝ) * sc.G * sc.T := by
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G := by nlinarith
    nlinarith
  have hPowBound_91 : sc.T ^ (c₁ + 2) ≤ sc.ω.Λ := by
    refine le_trans ?_ hΛ
    calc sc.T ^ (c₁ + 2) ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
      _ ≤ ((σ' : ℝ) * sc.G * sc.T) ^ c := pow_le_pow_left₀ (by linarith) hMulEqBy_162 c
  have hBad := ArtinLSeries.BoxTileEstimates.CoeNatInjectiveIteNonnegTheory.injectiveNeZMod_3 sc.ω c₁ ν injectiveInProof_270 s zMod_271 hT hkT hsetImpl.oneBound_4 hsetImpl.hLogLePow_5
    realInProof_57 realInProof_43 hPowBound_91
  have hCardIdentity_16 := hL c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hsetImpl J ν hkT realInProof_57 s realInProof_43 B' Z hBZ
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hCardIdentity_16 hBad) (two_mul _).symm.le ?_
  rintro P errInProof_14 ⟨hl, hinj, hsdImpl⟩
  refine ⟨hinj, hsdImpl, fun z hz hzi => ?_⟩
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  obtain ⟨-, -, hCStrictBound, hHNcard_3, -, -, -, hOneIdentity_12⟩ := id invLeInv.2
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hCStrictBound
  have logInProof_149 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hMvPolynomialEqZero_2 := sc.existsComputableEffectiveCase P errInProof_14
  have hByIdentity_108 : (100 : ℝ) ≤ sc.lo := by
    have h1 : sc.T ≤ g.β * sc.T := by nlinarith
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ logInProof_149 (by omega)
    linarith
  have naturalInProof_35 : 7 ≤ (P : ℕ) := by
    have : (7 : ℝ) ≤ (P : ℕ) := by linarith [hMvPolynomialEqZero_2.1]
    exact_mod_cast this
  have hY0Impl : 0 ≤ sc.Y := by linarith [hMvPolynomialEqZero_2.2]
  have hδ₁ : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
  have hValueNonneg_65 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
  obtain ⟨hp, realInProof_45⟩ := ArtinLSeries.BoxTileEstimates.SqrtLeSqrtSqrtSqTheory.powBoundInProof_426 (c := c) (n := sc.n) (k := k) (p := ((P : ℕ) : ℝ)) (by omega) hT hIndepGt
    hEquivMapDomain sc.logLe_3 hExpEqBy_9 hHiNonneg hMulLeCard hSubringEqBy_3 hLe_61 hδ₁ hΛ sc.powBoundInProof_91 hY0Impl (hOneIdentity_12.trans (mul_le_mul_of_nonneg_left hMvPolynomialEqZero_2.1 (by norm_num)))
  have hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ sc.τ / 4 := by
    intro α
    have hQ := hsetImpl.hPowBound_17 α
    have hc2Impl : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ logInProof_149 (by omega)
    have hSqrtBound_2 : 0 ≤ sc.Y ^ sc.n := pow_nonneg hY0Impl _
    have hQPos : (0 : ℝ) < Q α := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hTleImpl _ hsetImpl.card_le
    have hτ : g.β⁻¹ ≤ sc.τ := invLeInv.1.2
    have filterInProof_54 : (0 : ℝ) < g.β := by linarith
    have h1 : 10 * sc.Y ^ sc.n / Q α ≤ 10 / (g.β * sc.T) ^ 2 := by
      rw [div_le_div_iff₀ hQPos (by positivity)]
      have : sc.Y ^ sc.n * (g.β * sc.T) ^ 2 ≤ Q α :=
        le_trans (mul_le_mul_of_nonneg_left hc2Impl hSqrtBound_2) hQ
      linarith
    have h2 : sc.T * (10 / (g.β * sc.T) ^ 2) ≤ g.β⁻¹ / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num), inv_mul_eq_div, le_div_iff₀ filterInProof_54]
      have hOrderBound : 40 ≤ g.β * sc.T := by
        have : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hAddBound_15
        linarith
      have key : sc.T * 10 * 4 * g.β ≤ (g.β * sc.T) ^ 2 := by
        calc sc.T * 10 * 4 * g.β = 40 * (g.β * sc.T) := by ring
          _ ≤ (g.β * sc.T) * (g.β * sc.T) := mul_le_mul_of_nonneg_right hOrderBound (by positivity)
          _ = (g.β * sc.T) ^ 2 := by ring
      linarith [key]
    calc (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ sc.T * (10 / (g.β * sc.T) ^ 2) :=
          mul_le_mul hcard h1 (by positivity) (by linarith)
      _ ≤ g.β⁻¹ / 4 := h2
      _ ≤ sc.τ / 4 := by linarith
  have ecInProof_2 : ∀ α, eventProbability (fun ω => lieLeNorm (fun o => zMod_2 (B' o) (Z o) α) ω ≠
      ∑ β, (1 : Matrix σ σ ℤ) α β * lieLeNorm (fun o => zMod_2 (B' o) (Z o) β) ω) ≤ sc.τ / 4 := by
    intro α
    have h0 : eventProbability (fun ω => lieLeNorm (fun o => zMod_2 (B' o) (Z o) α) ω ≠
        ∑ β, (1 : Matrix σ σ ℤ) α β * lieLeNorm (fun o => zMod_2 (B' o) (Z o) β) ω) = 0 := by
      first
        | exact ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.valueEqZero_28 (fun ω h => h (by simp [Matrix.one_apply]))
        | simp [Matrix.one_apply, pr]
    rw [h0]
    exact div_nonneg sc.valuePos_2.le (by norm_num)
  obtain ⟨E, squarefreeInProof_10, hE1, -⟩ := ArtinLSeries.MatrixDimDimData.OneDivLeOneDivOfLeUnivEqEmptyTheory.zModNeSubmodule (1 : Matrix σ σ ℤ) errInProof_14
    (X := fun α o => zMod_2 (B' o) (Z o) α) (X' := fun α o => zMod_2 (B' o) (Z o) α) hUX ecInProof_2 hq
  have hZModIdentity_10 : SubmoduleCondition_2 sc.τ E (fun α => lieLeNorm fun o => zMod_2 (B' o) (Z o) α) :=
    ⟨squarefreeInProof_10, fun α => (hE1 α).trans (by linarith [sc.valuePos_2])⟩
  obtain ⟨hxl, hUniformPoints_3, uniformPoints_2⟩ := hl naturalInProof_35 E hZModIdentity_10
  have hDistLast : dist (D.z (Fin.last k)) (hi.toNNReal • (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z) ⊞₂
      entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B'))) ≤ η := by
    rw [RadialMetricAction.boxIdentity]
    exact hDi
  exact cardInProof_106 w sc e st (fun α => (J α).of_applyInProof) hsetImpl.le_one hsetImpl.finsuppEqAdd lo hi hsupp
    (fun α j μ h => ((J α).supp j μ h).1) hhi hlh σ' hσ1 realInProof_65 P naturalInProof_35 E squarefreeInProof_10 hk ν hinj s hsdImpl
    (fun u => (famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z))
    (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z) ⊞₂ entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B'))
    ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o))) hValueNonneg_65 hxl hUniformPoints_3 uniformPoints_2 D insertOnePoint hDz
    hDistLast hp realInProof_45 z hz hzi

end ArtinLSeries.BoxTileEstimates.CardInsertEqIteEiTheory
