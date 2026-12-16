import P.MixedShimuraVarieties.MixedShimuraData.ZmultiplesToLin
import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.ProjectiveVarietiesImpl
open Matrix Complex PureShimura PureShimura.L MixedShimura.S
open SiegelModularVarieties (idealMvPowerSeries_2 SubringIsHomogeneousOneData matrixSymplecticGroup ofRealIdentity derivationInProof)
open OptimalSubvarieties (analyticAtIdentity bkImpl detEqFromCols mulMembership e3Impl subringInProof_9 subalgebraInProof_3)
variable {n g r : ℕ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r}

def matrixInProof_328 {a b c d : Type} (f : c → a) (f' : d → b) : Matrix a b ℚ →ₗ[ℚ] Matrix c d ℚ :=
  ⟨⟨fun A => A.submatrix f f', fun _ _ => rfl⟩, fun _ _ => rfl⟩
def ex (R : Type) [Field R] {a b : Type} (f : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] Matrix a b ℚ) : MatrixMvPolynomialCondition n R →ₗ[R] Matrix a b R :=
  Fintype.linearCombination R fun i => mvPolynomialInProof_5 R (f (Pi.single i 1))
theorem piEqSumUnivMapSumEq {R : Type} [Field R] [CharZero R] {a b : Type} (f : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] Matrix a b ℚ) (φ : R →ₗ[ℚ] ℚ) (x : MatrixMvPolynomialCondition n R) :
    (ex R f x).map φ = f (φ ∘ x) := by
  rw [pi_eq_sum_univ' (φ ∘ x), map_sum, ex, Fintype.linearCombination_apply]
  refine (map_sum (φ.mapMatrix (m := a) (n := b)) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul f]
  exact mvPolynomialIdentity_39 φ _ _
section
variable {R : Type} [Field R] (a : matrixSymplecticGroup g R) (v : subringInProof_9 g r R) (v' : Matrix (Fin r) (idealMvPowerSeries_2 g) R) (S c d : subalgebraInProof_3 r R)
theorem submatrixEqV : (detEqFromCols a v v' S c d).submatrix (e3Impl g r ∘ .inl) (e3Impl g r ∘ .inr ∘ .inr) = v := by ext; simp [detEqFromCols]
theorem submatrixEqS : (detEqFromCols a v v' S c d).submatrix (e3Impl g r ∘ .inr ∘ .inl) (e3Impl g r ∘ .inr ∘ .inr) = S := by ext; simp [detEqFromCols]
theorem inrEqT (t : R) (j : Fin r) : analyticAtIdentity t a v S (e3Impl g r (.inr (.inr j))) (e3Impl g r (.inr (.inr j))) = t := by simp [analyticAtIdentity, detEqFromCols]
theorem valueEqZero_104 : bkImpl 0 v = 0 ∧ bkImpl v 0 = 0 ∧ bkImpl v v = 0 := by simp [bkImpl]
end
theorem subalgebraMulMembership {q : ℚ} {γ : matrixSymplecticGroup g ℚ} {b : subringInProof_9 g r ℚ} {c : subalgebraInProof_3 r ℚ} (h : subalgebraInProof q (γ - 1)) (h' : subalgebraInProof q b) (k : subalgebraInProof q (bᵀ * J (Fin g) ℚ * γ))
    (k' : subalgebraInProof q (c - (2 : ℚ)⁻¹ • (bᵀ * J (Fin g) ℚ * b))) : subalgebraInProof q (mulMembership γ b c - 1) := fun i j => by
  obtain ⟨i, rfl⟩ := (e3Impl g r).surjective i
  obtain ⟨j, rfl⟩ := (e3Impl g r).surjective j
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [mulMembership, detEqFromCols, Matrix.sub_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, one_apply, EmbeddingLike.apply_eq_iff_eq]
  exacts [by simpa [one_apply] using h i j, by simp, by simpa using h' i j, by simpa using k i j, by simp [one_apply],
    by simpa using k' i j, by simp, by simp, by simp [one_apply]]
theorem subalgebraInProof_68 : subalgebraInProof 1 (J (Fin g) ℚ) := .detEqFromCols subalgebraMatrix_5 submoduleEqElim.existsCharZeroIsAlgClosed submoduleEqElim subalgebraMatrix_5
theorem mvPolynomialIdentity_177 {R : Type} [Field R] [CharZero R] : mvPolynomialInProof_5 R (J (Fin g) ℚ) = J (Fin g) R := by
  ext (i | i) (j | j) <;> simp [mvPolynomialInProof_5, J, one_apply, apply_ite]
theorem mulIdentity_253 {R : Type} [CommRing R] {A : matrixSymplecticGroup g R} (h : SubringIsHomogeneousOneData A) : J (Fin g) R * Aᵀ = -(A * J (Fin g) R) := by
  have j := J_squared (Fin g) R
  unfold SubringIsHomogeneousOneData at h
  linear_combination (norm := noncomm_ring) -(J (Fin g) R * h * J (Fin g) R) + J (Fin g) R * Aᵀ * j + j * A * J (Fin g) R

variable (e : RankMatrixCondition D μ₀ r B 𝔲)
def primrecEqAdd : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ := matrixInProof_328 (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r)) ∘ₗ e.ρ
def idealSpan : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] subringInProof_9 g r ℚ := matrixInProof_328 (e3Impl g r ∘ .inl) (e3Impl g r ∘ .inr ∘ .inr) ∘ₗ e.ρ
def psImpl : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] subalgebraInProof_3 r ℚ := matrixInProof_328 (e3Impl g r ∘ .inr ∘ .inl) (e3Impl g r ∘ .inr ∘ .inr) ∘ₗ e.ρ
def isAlgClosedIsLocalRing (j : Fin r) : Matrix (idealMvPowerSeries_2 g) (Fin n) ℚ :=
  LinearMap.toMatrix' (⟨⟨fun A i => A i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ idealSpan e)
def submonoidInProof_6 (F : Fin r → Matrix (Fin n) (idealMvPowerSeries_2 g) ℚ) : Prop := ∑ j, isAlgClosedIsLocalRing e j * F j = 1 ∧ (∀ j v, F j *ᵥ v ∈ G D ℚ 1) ∧
  ∀ i j, F i * isAlgClosedIsLocalRing e j = if i = j then colIdentityMemValuationSubring D ℚ else 0
theorem idealSpanIdentity_5 (j : Fin r) (x : MatrixMvPolynomialCondition n ℚ) : isAlgClosedIsLocalRing e j *ᵥ x = fun i => idealSpan e x i j := by rw [← toLin'_apply, isAlgClosedIsLocalRing, toLin'_toMatrix']; rfl
theorem closedIffMvPolynomial {A : matrixSymplecticGroup g ℚ} {x y : MatrixMvPolynomialCondition n ℚ} : A * idealSpan e x = idealSpan e y ↔ ∀ j, A *ᵥ isAlgClosedIsLocalRing e j *ᵥ x = isAlgClosedIsLocalRing e j *ᵥ y := by
  simp only [idealSpanIdentity_5]
  exact ⟨fun h j => funext fun i => congrFun (congrFun h i) j, fun h => Matrix.ext fun i j => congrFun (h j) i⟩
theorem inj {x y : MatrixMvPolynomialCondition n ℚ} (h : e.ρ x = e.ρ y) (h' : e.α *ᵥ x = e.α *ᵥ y) : x = y :=
  sub_eq_zero.1 (e.inj.2.1 _ (by rw [map_sub, h, sub_self]) (by rw [mulVec_sub, h', sub_self]))
theorem freeAlgebraLePow : ∃ s : Matrix (Fin n) (Fin B.D.n) ℚ, e.α * s = 1 := by
  obtain ⟨s, h⟩ := (toLin' e.α).exists_rightInverse_of_surjective
    (Submodule.eq_top_of_finrank_eq (e.inj.1.trans (Module.finrank_fin_fun ℚ).symm))
  exact ⟨LinearMap.toMatrix' s, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', h, toLin'_one])⟩
theorem mvPolynomialIdentity_56 (x y : MatrixMvPolynomialCondition n ℚ) : e.α *ᵥ ad D.L ℚ x *ᵥ y = ad B.D.L ℚ (e.α *ᵥ x) *ᵥ e.α *ᵥ y := by
  rw [mulVec_mulVec, (e.colIdentity x).2.1, mulVec_mulVec]
variable {x y : MatrixMvPolynomialCondition n ℚ} {k : ℕ}
theorem valueEqZero_280 (h : x ∈ G D ℚ (k + 1)) : e.α *ᵥ x = 0 := by
  obtain ⟨s, hs⟩ := freeAlgebraLePow e
  have z : ∀ j, ∀ y ∈ G D ℚ j, (e.α *ᵥ y) ⬝ᵥ isKillingDistinct B.D.L ℚ *ᵥ e.α *ᵥ x = 0 := fun j y m => by
    have := vecMulTransposeDotProductMulVecEq (L := B.D.L) (e.α *ᵥ D.w) (e.α *ᵥ y) (e.α *ᵥ x)
    rw [← mvPolynomialIdentity_56, ← mvPolynomialIdentity_56, show ad D.L ℚ D.w *ᵥ y = _ from m, show ad D.L ℚ D.w *ᵥ x = _ from h, mulVec_smul, mulVec_smul, mulVec_smul,
      smul_dotProduct, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (by positivity)
  refine eq_zero_of_mulVec_eq_zero (detNeZero B.D.mem) (funext fun i => ?_)
  have := mulEqSubring (D := D) (s *ᵥ Pi.single i 1)
  rw [← one_mul ((_ *ᵥ _) i), ← single_dotProduct, ← one_mulVec (Pi.single i 1), ← hs, ← mulVec_mulVec, ← this, mulVec_add, mulVec_add,
    add_dotProduct, add_dotProduct, z _ _ (matrixEqZero_4 _), z _ _ (matrixEqOne_4 _), z _ _ (prodEqMul _)]
  simp
theorem subgroupEquivIdentity (x : MatrixMvPolynomialCondition n ℚ) : e.α *ᵥ subgroupEquiv_4 D ℚ *ᵥ x = e.α *ᵥ x := by
  conv_rhs => rw [← mulEqSubring (D := D) x, mulVec_add, mulVec_add, valueEqZero_280 e (k := 0) (matrixEqOne_4 x), valueEqZero_280 e (k := 1) (prodEqMul x), add_zero, add_zero]
theorem subgroupEquivIff : e.α *ᵥ x = 0 ↔ subgroupEquiv_4 D ℚ * ad D.L ℚ x = 0 := by
  obtain ⟨s, hs⟩ := freeAlgebraLePow e
  refine ⟨fun h => aEqB_2 fun v => ?_, fun h => xEqZero_2 B.D.mem (aEqB_2 fun v => ?_)⟩
  · rw [subgroupEquivIdentity_7, ← mulVec_mulVec, e.inj.2.2.2 _ (matrixEqZero_4 x) ((subgroupEquivIdentity e x).trans h) _ (matrixEqZero_4 v), zero_mulVec]
  · rw [← one_mulVec v, ← hs, ← mulVec_mulVec, ← mvPolynomialIdentity_56, ← subgroupEquivIdentity, mulVec_mulVec _ (subgroupEquiv_4 D ℚ), h, zero_mulVec, mulVec_zero, zero_mulVec]
theorem subringInProof_25 : e.α *ᵥ D.w = 0 := (subgroupEquivIff e).2 (aEqB_2 fun v => by
  rw [subgroupEquivIdentity_7, ← mulVec_mulVec, show subgroupEquiv_4 D ℚ *ᵥ D.w = D.w from (subgroupEquivEqBinaryPolynomial_2 finsuppStrictBound).1, show ad D.L ℚ D.w *ᵥ _ = _ from matrixEqZero_4 v]; simp)
variable (a : SubmoduleFrameSubalgebraEmbGraphData)
include a
theorem evalEqUniv_2 {t A v S} (h : e.ρ x = analyticAtIdentity t A v S) : primrecEqAdd e x = A ∧ idealSpan e x = v ∧ psImpl e x = S :=
  ⟨(congrArg OptimalSubvarieties.coeffMembership h).trans ((a.l.extInProof_7 g r).1 ℚ t t t A A v v S S).2.2.1, (congrArg (matrixInProof_328 _ _) h).trans (submatrixEqV ..),
    (congrArg (matrixInProof_328 _ _) h).trans (submatrixEqS ..)⟩
theorem idealSpanIdentity_4 (x : MatrixMvPolynomialCondition n ℚ) : (∃ t, e.ρ x = analyticAtIdentity t (primrecEqAdd e x) (idealSpan e x) (psImpl e x)) ∧ SubringIsHomogeneousOneData (primrecEqAdd e x) ∧ (psImpl e x).IsSymm := by
  obtain ⟨s, c, h⟩ := (e.colIdentity x).1
  obtain ⟨A, v, S, i, j, h⟩ := ((a.l.extInProof_7 g r).2.1 ℚ _ (-c)).1 ⟨s, by simpa using h⟩
  obtain ⟨rfl, rfl, rfl⟩ := evalEqUniv_2 e a h
  exact ⟨⟨_, h⟩, i, j⟩
theorem mulIdentity_239 (c t : ℚ) (A : matrixSymplecticGroup g ℚ) (v : subringInProof_9 g r ℚ) (S) : c • analyticAtIdentity t A v S = analyticAtIdentity (c * t) (c • A) (c • v) (c • S) := by
  have := ((a.l.extInProof_7 g r).1 ℚ t t (c - 1) A A v v S S).1
  simpa [sub_smul, sub_mul] using this
theorem opMvPolynomial : e.ρ D.w = analyticAtIdentity (-1) 0 0 0 := by rw [e.inj.2.2.1, OptimalSubvarieties.submatrixIdentity_2, ← neg_one_smul ℚ, mulIdentity_239 a]; simp
theorem idealSpanIdentity_15 {t t'} (h : e.ρ x = analyticAtIdentity t (primrecEqAdd e x) (idealSpan e x) (psImpl e x)) (h' : e.ρ y = analyticAtIdentity t' (primrecEqAdd e y) (idealSpan e y) (psImpl e y)) :
    e.ρ (ad D.L ℚ x *ᵥ y) = analyticAtIdentity 0 (primrecEqAdd e x * primrecEqAdd e y - primrecEqAdd e y * primrecEqAdd e x) (primrecEqAdd e x * idealSpan e y - primrecEqAdd e y * idealSpan e x + t' • idealSpan e x - t • idealSpan e y)
      (bkImpl (idealSpan e x) (idealSpan e y) + (2 * t') • psImpl e x - (2 * t) • psImpl e y) := by
  rw [(e.colIdentity x).2.2, h, h']
  exact ((a.l.extInProof_7 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 (idealSpanIdentity_4 e a x).2.1 (idealSpanIdentity_4 e a y).2.1
theorem finrankLeMinpoly (h : x ∈ G D ℚ k) : e.ρ ((k : ℚ) • x) = analyticAtIdentity 0 0 (idealSpan e x) ((2 : ℚ) • psImpl e x) := by
  obtain ⟨p1, p2, p3Impl⟩ := evalEqUniv_2 e a (opMvPolynomial e a)
  obtain ⟨t, ht⟩ := (idealSpanIdentity_4 e a x).1
  rw [← show ad D.L ℚ D.w *ᵥ x = _ from h, idealSpanIdentity_15 e a (t := -1) (by rw [p1, p2, p3Impl, opMvPolynomial e a]) ht, p1, p2, p3Impl]
  simp [bkImpl]
theorem g0Impl (h : x ∈ G D ℚ 0) : idealSpan e x = 0 ∧ psImpl e x = 0 := by
  obtain ⟨-, p, q⟩ := evalEqUniv_2 e a (finrankLeMinpoly e a h)
  exact ⟨by simpa using p.symm, by simpa using q.symm⟩
theorem cartanMatrixIdentity (h : x ∈ G D ℚ 1) : e.ρ x = analyticAtIdentity 0 0 (idealSpan e x) 0 := by
  have := finrankLeMinpoly e a h
  rw [Nat.cast_one, one_smul] at this
  rw [this, show psImpl e x = 0 by linear_combination (norm := module) -(evalEqUniv_2 e a this).2.2, smul_zero]
theorem univIdentity_2 (h : x ∈ G D ℚ 2) : e.ρ x = analyticAtIdentity 0 0 0 (psImpl e x) := by
  have := finrankLeMinpoly e a h
  have p := (evalEqUniv_2 e a this).2.1
  rw [map_smul, Nat.cast_ofNat] at p this
  rw [show idealSpan e x = 0 by linear_combination (norm := module) p] at this
  simpa [mulIdentity_239 a, smul_smul] using congrArg ((2 : ℚ)⁻¹ • ·) this
theorem pPImpl (x : MatrixMvPolynomialCondition n ℚ) : primrecEqAdd e (subgroupEquiv_4 D ℚ *ᵥ x) = primrecEqAdd e x ∧ idealSpan e (colIdentityMemValuationSubring D ℚ *ᵥ x) = idealSpan e x ∧ psImpl e (BinaryPolynomialImpl D ℚ *ᵥ x) = psImpl e x := by
  have h0 := g0Impl e a (matrixEqZero_4 x)
  have h1 := evalEqUniv_2 e a (cartanMatrixIdentity e a (matrixEqOne_4 x))
  have h2 := evalEqUniv_2 e a (univIdentity_2 e a (prodEqMul x))
  refine ⟨?_, ?_, ?_⟩ <;> conv_rhs => rw [← mulEqSubring (D := D) x, map_add, map_add]
  exacts [by rw [h1.1, h2.1]; simp, by rw [h0.1, h2.2.1]; simp, by rw [h0.2, h1.2.2]; simp]
theorem mulIdentity_321 (j : Fin r) : isAlgClosedIsLocalRing e j * colIdentityMemValuationSubring D ℚ = isAlgClosedIsLocalRing e j := aEqB_2 fun v => by rw [← mulVec_mulVec, idealSpanIdentity_5, idealSpanIdentity_5, (pPImpl e a v).2.1]
theorem mk (t : ℚ) (x y z : MatrixMvPolynomialCondition n ℚ) : ∃ u, e.ρ u = analyticAtIdentity t (primrecEqAdd e x) (idealSpan e y) (psImpl e z) ∧ e.α *ᵥ u = e.α *ᵥ x := by
  obtain ⟨c, h⟩ := (idealSpanIdentity_4 e a (subgroupEquiv_4 D ℚ *ᵥ x)).1
  refine ⟨subgroupEquiv_4 D ℚ *ᵥ x + (c - t) • D.w + (1 : ℚ) • colIdentityMemValuationSubring D ℚ *ᵥ y + (1 : ℚ) • BinaryPolynomialImpl D ℚ *ᵥ z, ?_, ?_⟩
  · simp only [map_add, map_smul]
    rw [h, opMvPolynomial e a, cartanMatrixIdentity e a (matrixEqOne_4 y), univIdentity_2 e a (prodEqMul z), (g0Impl e a (matrixEqZero_4 x)).1, (g0Impl e a (matrixEqZero_4 x)).2, (pPImpl e a x).1, (pPImpl e a y).2.1, (pPImpl e a z).2.2]
    simp only [((a.l.extInProof_7 g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    simp
  · simp only [mulVec_add, mulVec_smul, subgroupEquivIdentity, subringInProof_25, valueEqZero_280 e (k := 0) (matrixEqOne_4 y), valueEqZero_280 e (k := 1) (prodEqMul z), smul_zero, add_zero]
theorem projectiveVarieties : ∃ F, submonoidInProof_6 e F := by
  have c : ∀ v : Fin r → MatrixMvPolynomialCondition n ℚ, (fun i => ∑ j, e.ρ (v j) (e3Impl g r (.inl i)) (e3Impl g r (.inr (.inr j)))) = ∑ j, isAlgClosedIsLocalRing e j *ᵥ v j :=
    fun v => funext fun i => by simp only [Finset.sum_apply, idealSpanIdentity_5]; rfl
  choose v m h using fun k : idealMvPowerSeries_2 g => e.col.surjOn (Set.mem_univ (Pi.single k 1))
  have h1 : ∑ j, isAlgClosedIsLocalRing e j * (of fun l k => v k j l) = 1 := Matrix.ext fun i k => by
    have := congrFun ((c _).symm.trans (h k)) i
    rw [Finset.sum_apply] at this
    rw [Matrix.sum_apply, one_apply, ← Pi.single_apply k (1 : ℚ) i, ← this]; rfl
  have h2 : ∀ j u, (of fun l k => v k j l) *ᵥ u ∈ G D ℚ 1 := fun j u => by
    rw [mulVec_eq_sum]
    exact sum_mem fun k _ => by rw [op_smul_eq_smul]; exact (G D ℚ 1).smul_mem _ (m k j)
  refine ⟨_, h1, h2, fun i j => aEqB_2 fun x => ?_⟩
  refine (congrFun (e.col.injOn (x₁ := fun i => ((of fun l k => v k i l) * isAlgClosedIsLocalRing e j) *ᵥ x) (x₂ := fun i => (if i = j then colIdentityMemValuationSubring D ℚ else 0) *ᵥ x)
    (fun i => by simp only [← mulVec_mulVec]; exact h2 i _) (fun i => ?_) ((c _).trans (.trans ?_ (c _).symm))) i)
  · by_cases h : i = j <;> simp only [h, if_true, if_false, zero_mulVec]
    exacts [matrixEqOne_4 x, (G D ℚ 1).zero_mem]
  · simp only [mulVec_mulVec, ← sum_mulVec, ← Matrix.mul_assoc, ← Matrix.sum_mul, h1, Matrix.one_mul]
    rw [Finset.sum_eq_single j (fun i _ h => by simp [h]) (by simp), if_pos rfl, mulIdentity_321 e a]
variable (h₀ : μ₀ ∈ pts D)
include h₀
omit a in
theorem idealSpanBinaryPolynomial : rangeFilter D := let ⟨_, _, _, p, _⟩ := h₀; minAnalyticAt p
theorem natDegreeIdentity (x : MatrixMvPolynomialCondition n ℚ) : e.ρ x = analyticAtIdentity (-mapDomainEqDegree D ℚ x) (primrecEqAdd e x) (idealSpan e x) (psImpl e x) := by
  obtain ⟨t, h⟩ := (idealSpanIdentity_4 e a x).1
  refine h.trans (((a.l.extInProof_7 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.2 ⟨?_, rfl, rfl, rfl⟩)
  by_cases z : BinaryPolynomialImpl D ℚ = 0
  · obtain ⟨J, -, -, p, -⟩ := id h₀
    obtain ⟨χ, p1⟩ := p.2.2.1
    have z1Impl : colIdentityMemValuationSubring D ℚ = 0 := aEqB_29 (R := ℝ) (mvPolynomialIdentity_71.trans (aEqB_2 fun v => by
      by_contra c
      have := (p1 _ (matrixEqOne_4 v)).2 (by simpa [mvPolynomialInProof_5] using c)
      rw [← (mulEqE (addMembership_2 (matrixEqOne_4 v) (addMembership_2 p.1 (matrixEqOne_4 v)))).2.2, ← mvPolynomialEqBinaryPolynomial, z] at this
      simp [mvPolynomialInProof_5] at this))
    have w : D.w = 0 := (minAnalyticAt p).resolve_right (by
      rw [tailIdentity, traceIdentity D.w, show ad D.L ℚ D.w = 0 from aEqB_2 fun v => by
        have := matrixEqZero_4 (D := D) v
        rw [show subgroupEquiv_4 D ℚ *ᵥ v = v by simpa [z, z1Impl] using mulEqSubring (D := D) v] at this
        simpa using (show ad D.L ℚ D.w *ᵥ v = _ from this)]
      simp)
    have := opMvPolynomial e a
    rw [w, map_zero, ← zero_smul ℚ (analyticAtIdentity 0 0 0 0), mulIdentity_239 a] at this
    exact .inl ((((a.l.extInProof_7 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 this).1.resolve_right (by simp))
  · obtain ⟨v, c⟩ := not_forall.1 (mt aEqB_2 z)
    have m := prodEqMul (D := D) v
    have p := evalEqUniv_2 e a (univIdentity_2 e a m)
    have := (evalEqUniv_2 e a (idealSpanIdentity_15 e a h (t' := 0) (by rw [p.1, p.2.1, univIdentity_2 e a m, p.2.2]))).2.2
    rw [mulIdentity_77 (idealSpanBinaryPolynomial h₀) x m, map_smul, p.2.1, (valueEqZero_104 _).2.1, mul_zero, zero_smul, add_zero, zero_sub, eq_neg_iff_add_eq_zero, ← add_smul] at this
    refine .inr (by linear_combination 2⁻¹ * (smul_eq_zero.1 this).resolve_right fun s => c (e.inj.2.1 _ ?_ (valueEqZero_280 e m) ▸ by simp))
    rw [univIdentity_2 e a m, s, ← zero_smul ℚ (analyticAtIdentity 0 0 0 0), mulIdentity_239 a]; simp
theorem idealSpanIdentity_10 (x y : MatrixMvPolynomialCondition n ℚ) : primrecEqAdd e (ad D.L ℚ x *ᵥ y) = primrecEqAdd e x * primrecEqAdd e y - primrecEqAdd e y * primrecEqAdd e x ∧
    idealSpan e (ad D.L ℚ x *ᵥ y) = primrecEqAdd e x * idealSpan e y - primrecEqAdd e y * idealSpan e x + -mapDomainEqDegree D ℚ y • idealSpan e x - -mapDomainEqDegree D ℚ x • idealSpan e y ∧
    psImpl e (ad D.L ℚ x *ᵥ y) = bkImpl (idealSpan e x) (idealSpan e y) + (2 * -mapDomainEqDegree D ℚ y) • psImpl e x - (2 * -mapDomainEqDegree D ℚ x) • psImpl e y :=
  evalEqUniv_2 e a (idealSpanIdentity_15 e a (natDegreeIdentity e a h₀ x) (natDegreeIdentity e a h₀ y))
omit a h₀ in
theorem existsEndIsPrimitiveRoot (h : subgroupEquiv_4 D ℚ *ᵥ y = 0) : mapDomainEqDegree D ℚ y = 0 := by
  rw [← mulEqSubring (D := D) y, h, zero_add, mapDomainEqDegree, add_dotProduct, ← mapDomainEqDegree, ← mapDomainEqDegree, valueEqZero_193 (k := 0) (matrixEqOne_4 y), valueEqZero_193 (k := 1) (prodEqMul y), add_zero]
theorem avImpl (x : MatrixMvPolynomialCondition n ℚ) (h : subgroupEquiv_4 D ℚ *ᵥ y = 0) : primrecEqAdd e x * idealSpan e y = idealSpan e (ad D.L ℚ x *ᵥ y - mapDomainEqDegree D ℚ x • y) := by
  rw [map_sub, map_smul, (idealSpanIdentity_10 e a h₀ x y).2.1, existsEndIsPrimitiveRoot h, ← (pPImpl e a y).1, h]; simp
theorem sumLeIsNonarchimedean (h' : subgroupEquiv_4 D ℚ *ᵥ x = 0) (h : subgroupEquiv_4 D ℚ *ᵥ y = 0) : bkImpl (idealSpan e x) (idealSpan e y) = psImpl e (ad D.L ℚ x *ᵥ y) := by
  rw [(idealSpanIdentity_10 e a h₀ x y).2.2, existsEndIsPrimitiveRoot h, existsEndIsPrimitiveRoot h']; simp
end MixedShimura.ProjectiveVarietiesImpl
