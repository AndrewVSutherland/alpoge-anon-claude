module
public import P.BombieriLangHeights.IdealSheafHeights.IsAlgebraicGen
public import P.BombieriLangHeights.IdealSheafHeights.Derivation2
public import P.BombieriLangHeights.IdealSheafHeights.AevalEqMvPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic.CharZeroIntermediateFieldCondition_4.TagMatrixIccData
open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open Arithmetic.ExplicitHeights Arithmetic.ExplicitHeights.PairRegularCondition

theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {a : K} {g g' : ℕ}
    (h : AlgOfSize g y a) (hg : g ≤ g') : AlgOfSize g' y a := by
  obtain ⟨H, hH, ⟨h₁, h₂⟩, hz⟩ := h
  exact ⟨H, hH, ⟨h₁.trans hg, h₂.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem aevalEqAlgebraMap_3 {σ K : Type} [Field K] {p : MvPolynomial σ ℤ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : K) (x : σ → K) :
    aeval (fun i => c * x i) p = c ^ d * aeval x p := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdegImpl := hp (mem_support_iff.1 hs)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hd : ∑ i ∈ s.support, s i = d := by
    rw [← hdegImpl]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hd]
  ring

theorem aevalIdentity_269 (P : Pair) (b : Fin (P.M + 1)) (j : Fin P.r) :
    aeval (fun i => P.x i / P.x b) (P.g j) = (P.x b)⁻¹ ^ P.deg j * aeval P.x (P.g j) := by
  rw [← aevalEqAlgebraMap_3 (P.homogeneous j)]
  simp only [div_eq_inv_mul]

theorem quotOfSize_2 (P : Pair) {g : ℕ} (hg : 1 ≤ g) (i b : Fin (P.M + 1)) :
    QuotOfSize g P.x (P.x i / P.x b) := by
  have hX : ∀ l : Fin (P.M + 1), Bounded g (X l : MvPolynomial (Fin (P.M + 1)) ℤ) := fun l =>
    ⟨by simpa using hg, by simp [support_X, coeff_X, Nat.one_le_two_pow]⟩
  exact ⟨X i, X b, hX i, hX b, by simpa using P.x_ne b, by simp [mul_div_cancel₀ _ (P.x_ne b)]⟩

theorem quotOfSizeAeval (P : Pair) {g : ℕ} (b : Fin (P.M + 1)) {j : Fin P.r}
    (hj : Bounded g (P.g j)) (hNeInProof : aeval P.x (P.g j) ≠ 0) :
    QuotOfSize g P.x (aeval (fun i => P.x i / P.x b) (P.g j)) := by
  have hdegImpl : P.deg j ≤ g := by
    rw [← (P.homogeneous j).totalDegree fun h => hNeInProof (by simp [h])]
    exact hj.1
  refine ⟨P.g j, X b ^ P.deg j, hj, ⟨by simpa using hdegImpl, ?_⟩,
    by simpa using pow_ne_zero _ (P.x_ne b), ?_⟩
  · simp [X_pow_eq_monomial, support_monomial, Nat.one_le_two_pow]
  · rw [aevalIdentity_269, map_pow, aeval_X, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (P.x_ne b)), one_mul]

theorem matrixDetMemO_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (bGt : SizeCalculus.ModelCondition G)
    (alg : IsAlgClosedValuationSubringCondition G) (unit : IsAlgClosedValuationSubringCondition_3 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : AlgebraicIndependentAlgOfSize g P T) (O : ValuationSubring P.K)
    (b : Fin (P.M + 1)) (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O)
    (q : PrimeSpectrum (P.chart b))
    (hq : ∀ s : P.chart b, s ∉ q.asIdeal → O.valuation (s : P.K) = 1)
    (v : Fin P.n → P.K) (hvImpl : P.matrixDet v ≠ 0)
    (hbound : ∀ i a, AlgOfSize (G (G (G g))) (P.x ∘ T) a → derivationInProof_17 P v i a / a ∈ O)
    (w : Fin P.n → P.K) (hw : ∀ l, P.AevalCondition_8 b q (w l)) :
    P.matrixDet w / P.matrixDet v ∈ O := by
  classical
  let φ : P.K →ₐ[ℚ] AlgebraicClosure P.K := IsScalarTower.toAlgHom ℚ P.K (AlgebraicClosure P.K)
  obtain ⟨O', hO'⟩ := algebraMapIff_7 O
  have hTB := isTranscendenceBasisAlgebraMap hP
  let E : FieldCharZeroCharZeroQuotData := ⟨AlgebraicClosure P.K, Fin P.n, algebraMap P.K _ ∘ P.x ∘ T, hTB.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  let E₀ : FieldCharZeroCharZeroQuotData := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  obtain ⟨j₀, hMulLeAdd⟩ := P.proper
  have hr : 1 ≤ P.r := Fin.pos j₀
  have hM : P.M + 1 ≤ g := by have := hP.1; omega
  have hn : P.n ≤ g := by
    have hinj : Function.Injective T := fun a c h => hP.2.1.injective (by simp [h])
    have := Fintype.card_le_of_injective T hinj
    simp only [Fintype.card_fin] at this
    omega
  have hg₁ : g ≤ G g := (hG.valuationStrictBound_2 g).le
  have hg₂ : G g ≤ G (G g) := hG.1 hg₁
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = algebraMap P.K _ q from (map_ratCast _ q).symm, hO']
    exact hQ q
  have hsize : ∀ a, QuotOfSize g P.x a → AlgOfSize (G g) E.y (algebraMap P.K _ a) := fun a ha =>
    (algOfSizeIff_3 _ _ _).2 ((bGt.2.1 E₀ g (Fin (P.M + 1))).1 P.x a hP.2.2.1 ha)
  have finInfLeD : E.FamImpl (G (G g)) (algebraMap P.K E.K ∘ P.x) := by
    refine ⟨by simp only [E, Fintype.card_fin]; omega, by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩
    exact (algOfSizeIff_3 _ _ _).2 (algOfSize (hP.2.2.1 l) (hg₁.trans hg₂))
  let A : Set E.K := Set.range fun i => algebraMap P.K _ (P.x i / P.x b)
  let h₀ : P.K := aeval (fun i => P.x i / P.x b) (P.g j₀)
  have hA : ∀ c ∈ P.chart b, algebraMap P.K E.K c ∈ Algebra.adjoin ℚ A := by
    intro c hc
    have : Algebra.adjoin ℚ A = (P.chart b).map φ := by
      rw [Pair.chart, AlgHom.map_adjoin, ← Set.range_comp]
      rfl
    rw [this]
    exact Subalgebra.mem_map.2 ⟨c, hc, rfl⟩
  have hh₀ : h₀ ∈ P.chart b := by
    change aeval _ (P.g j₀) ∈ _
    induction P.g j₀ using MvPolynomial.induction_on with
    | C a => simp
    | add p p' hp hp' => simp only [map_add]; exact add_mem hp hp'
    | mul_X p i hp => simpa using mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have coeffInProof_56 : ∀ a ∈ insert (algebraMap P.K E.K h₀) A, AlgOfSize (G g) E.y a ∧ a ∈ O' := by
    rintro a (rfl | ⟨i, rfl⟩)
    · exact ⟨hsize _ (quotOfSizeAeval P b (hP.2.2.2 j₀) hMulLeAdd),
        (hO' _).2 (aMemO_6 P O b hQ hx hh₀)⟩
    · exact ⟨hsize _ (quotOfSize_2 P (by omega) i b), (hO' _).2 (hx i)⟩
  have hNeInProof : algebraMap P.K E.K h₀ ≠ 0 := by
    rw [ne_eq, map_eq_zero, show h₀ = _ from aevalIdentity_269 P b j₀]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (P.x_ne b))) hMulLeAdd
  have key : ∀ l i, derivationInProof_17 P v i (w l) / w l ∈ O := by
    intro l i
    obtain ⟨D, hD⟩ := algebraMapIdentity_86 (derivationInProof_17 P v i)
    have hEncardLePow : AlgOfSizeStrictCondition E O' False D (gen (algebraMap P.K E.K ∘ P.x)) (G (G (G g))) := by
      intro a ha hs
      obtain ⟨a₀, rfl⟩ := algebraMapEqZ P ha
      refine ⟨?_, fun h => h.elim⟩
      rw [hD, ← map_div₀, O'.valuation_le_one_iff, hO']
      exact hbound i a₀ ((algOfSizeIff_3 _ _ _).1 hs)
    have hB₂ : AlgOfSizeStrictCondition E O' False D Set.univ (G (G g)) := fun a _ ha =>
      alg E O' (G (G g)) (Fin (P.M + 1)) (algebraMap P.K E.K ∘ P.x) hQ' finInfLeD False D hEncardLePow a
        (isAlgebraicGen P a) ha
    obtain ⟨N, ⟨s, hs, hMulMemAdjoin⟩, ⟨s', hs', hSubfieldIdentityIdentity⟩⟩ := (hw l).2 j₀
    have hu := unit E O' (G g) A (algebraMap P.K E.K h₀) (algebraMap P.K E.K (w l))
      (algebraMap P.K E.K s) (algebraMap P.K E.K s') N D hQ' hTB
      (by simp only [E, Fintype.card_fin]; omega) coeffInProof_56 hNeInProof
      (wEqOne hO' (hq s hs))
      (wEqOne hO' (hq s' hs')) ?_ hB₂
    · rwa [hD, ← map_div₀, hO'] at hu
    · rintro a (rfl | rfl | rfl | rfl)
      · exact hA _ s.2
      · exact hA _ s'.2
      · rw [← map_pow, ← map_mul, ← map_mul]
        exact hA _ hMulMemAdjoin
      · rw [← map_inv₀, ← map_pow, ← map_mul, ← map_mul]
        exact hA _ hSubfieldIdentityIdentity
  rw [matrixDetEqMatrix P v hvImpl w, mul_div_assoc, div_self hvImpl, mul_one]
  let B : Matrix (Fin P.n) (Fin P.n) O := Matrix.of fun l i => ⟨_, key l i⟩
  have hB : (Matrix.of fun l i => derivationInProof_17 P v i (w l) / w l) = O.subtype.mapMatrix B := by
    ext l i
    rfl
  rw [hB, ← RingHom.map_det]
  exact (Matrix.det B).2

end Arithmetic.CharZeroIntermediateFieldCondition_4.TagMatrixIccData
