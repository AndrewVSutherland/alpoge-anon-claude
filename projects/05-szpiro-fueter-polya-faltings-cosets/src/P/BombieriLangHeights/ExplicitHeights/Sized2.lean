module
public import P.BombieriLangHeights.ExplicitHeights.AlgOfSizeGt
public import P.BombieriLangHeights.ExplicitHeights.FactorialLePow

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.LiftHeightTransferCondition
open AbcStatement NumberField MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.UltrafilterLogDerivatives

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, he⟩

private theorem addBound_6 (hP : AlgebraicIndependentAlgOfSize g P T) : P.n ≤ g := by
  have h1 := Fintype.card_le_of_injective T fun a b h => hP.2.1.injective (congrArg P.x h)
  simp only [Fintype.card_fin] at h1
  obtain ⟨j, -⟩ := P.proper
  have h2 := hP.1
  have h3 := j.pos
  omega

theorem algOfSize_107 (hG : ValuationCondition G) (hS : SizeCalculus.ModelCondition G) (hD : HeightBounds.ArithmeticEffectiveFormCondition P T) {m k N : ℕ}
    {f : Fin N → P.K} (hf : QuotOfSizeMatrixDetCondition g P T m k f) :
    (∀ i, AlgOfSize (G^[6] g) (P.x ∘ T) (f i) ∧ AlgOfSize (G^[6] g) (P.x ∘ T) (f i)⁻¹) ∧
    ∀ J : P.K, AlgOfSize (G^[6] g) (P.x ∘ T) J → ∀ i b,
      AlgOfSize (G^[8] g) (P.x ∘ T) (P.x b ^ k * J ^ m / f i) := by
  classical
  obtain ⟨phiInProof_4, toSInProof, -⟩ := hS
  obtain ⟨hP, hmkImpl, hq⟩ := hf
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun hij => hG.powLeSize hij le_rfl
  have hs : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have hind : AlgebraicIndependent ℚ (P.x ∘ T) := hP.2.1
  let E := indepInProof_9 P T hind
  have hx : ∀ b, AlgOfSize g (P.x ∘ T) (P.x b) := hP.2.2.1
  have up : ∀ {i j : ℕ} {a : P.K}, AlgOfSize (G^[i] g) (P.x ∘ T) a → i ≤ j →
      AlgOfSize (G^[j] g) (P.x ∘ T) a :=
    fun h hij => algOfSize h (hmono hij)
  have mul : ∀ {i} {a b : P.K}, AlgOfSize (G^[i] g) (P.x ∘ T) a → AlgOfSize (G^[i] g) (P.x ∘ T) b →
      AlgOfSize (G^[i + 1] g) (P.x ∘ T) (a * b) := fun ha hb => by
    rw [← hs]; exact (phiInProof_4 E _ _ _ ha hb).2.1
  have inv : ∀ {i} {a : P.K}, AlgOfSize (G^[i] g) (P.x ∘ T) a →
      AlgOfSize (G^[i + 1] g) (P.x ∘ T) a⁻¹ :=
    fun ha => by rw [← hs]; exact (phiInProof_4 E _ _ _ ha ha).2.2.2.1
  have hxi : ∀ i b, AlgOfSize (G^[i] g) (P.x ∘ T) (P.x b) := fun i b =>
    up (i := 0) (hx b) (Nat.zero_le i)
  have zero : ∀ i, AlgOfSize (G^[i + 1] g) (P.x ∘ T) (0 : P.K) := fun i => by
    have h := (phiInProof_4 E _ _ _ (hxi i 0) (hxi i 0)).2.2.2.2.2 0 (by simp)
    rw [hs, Int.cast_zero] at h
    exact h
  have det : ∀ {i} {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι P.K),
      Fintype.card ι ≤ G^[i] g → (∀ a b, AlgOfSize (G^[i] g) (P.x ∘ T) (A a b)) →
      AlgOfSize (G^[i + 1] g) (P.x ∘ T) A.det := fun A hc hA => by
    rw [← hs]; exact (toSInProof E _ _).2 A hc hA
  have diag : ∀ (i : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → P.K),
      Fintype.card ι ≤ G^[i + 1] g →
      (∀ a, AlgOfSize (G^[i + 1] g) (P.x ∘ T) (v a)) →
      AlgOfSize (G^[i + 2] g) (P.x ∘ T) (Matrix.diagonal v).det := fun i _ _ _ v hc hvImpl => by
    refine det (i := i + 1) _ hc fun a b => ?_
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact hvImpl a
    · exact zero i
  have hJImpl : P.matrixDet (P.x ∘ T) = (∏ i, P.x (T i))⁻¹ := matrixDetEqProd hD
  have hJ0Impl : P.matrixDet (P.x ∘ T) ^ m ≠ 0 := by
    rw [hJImpl]
    exact pow_ne_zero _ (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => P.x_ne _))
  have hJLeIsLocalRing : P.matrixDet (P.x ∘ T) ^ m =
      (Matrix.diagonal fun p : Fin P.n × Fin m => (P.x (T p.1))⁻¹).det := by
    rw [Matrix.det_diagonal, Fintype.prod_prod_type, hJImpl]
    simp [Finset.prod_pow, Finset.prod_inv_distrib]
  have hJs : AlgOfSize (G^[2] g) (P.x ∘ T) (P.matrixDet (P.x ∘ T) ^ m) := by
    rw [hJLeIsLocalRing]
    refine diag 0 _ ?_ fun p => ?_
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact hG.mulLeMax (i := 0) (addBound_6 hP) (by simp; omega)
    · exact inv (i := 0) (hx _)
  have hf1 : ∀ i, AlgOfSize (G^[3] g) (P.x ∘ T) (f i) := fun i => by
    have hDegreeOfNeZero : AlgOfSize (G^[1] g) (P.x ∘ T) (f i / P.matrixDet (P.x ∘ T) ^ m) := by
      rw [Function.iterate_one]; exact (toSInProof E g _).1 P.x _ hx (hq i)
    have h := mul (up hDegreeOfNeZero (by norm_num)) hJs
    rwa [div_mul_cancel₀ _ hJ0Impl] at h
  have hf : ∀ i, AlgOfSize (G^[6] g) (P.x ∘ T) (f i) ∧ AlgOfSize (G^[6] g) (P.x ∘ T) (f i)⁻¹ :=
    fun i => ⟨up (hf1 i) (by norm_num), up (inv (hf1 i)) (by norm_num)⟩
  refine ⟨hf, fun J diagInProof i b => ?_⟩
  have hprodImpl : P.x b ^ k * J ^ m / f i = (Matrix.diagonal (Sum.elim (fun _ : Fin k => P.x b)
      (Sum.elim (fun _ : Fin m => J) fun _ : Unit => (f i)⁻¹))).det := by
    rw [Matrix.det_diagonal, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp [div_eq_mul_inv, mul_assoc]
  rw [hprodImpl]
  refine up (diag 5 _ ?_ fun a => ?_) (by norm_num)
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have := hG.addLeMax (5 + 1) g
    omega
  · rcases a with a | a | a
    · exact hxi _ b
    · exact diagInProof
    · exact (hf i).2

theorem sizedInProof_19 (hG : ValuationCondition G) (hS : SizeCalculus.ModelCondition G) (hD : HeightBounds.ArithmeticEffectiveFormCondition P T) {m k N t : ℕ}
    {f : Fin N → P.K} (hf : QuotOfSizeMatrixDetCondition g P T m k f) (ht : t ≤ g) {u : Fin t → P.K}
    (hu : ∀ l, QuotOfSize g P.x (u l)) :
    SizedImpl P T (G^[8] g) m k u f := by
  obtain ⟨hc, hr, hu', hj, hform⟩ := algOfSizeGt_2 hG hS hf.1 hD u hu
  obtain ⟨hsecImpl, hquot⟩ := algOfSize_107 hG hS hD hf
  have up : ∀ {a : P.K}, AlgOfSize (G^[6] g) (P.x ∘ T) a → AlgOfSize (G^[8] g) (P.x ∘ T) a :=
    fun h => algOfSize h (hG.powLeSize (by norm_num) le_rfl)
  have hM : P.M ≤ g := by have := hf.1.1; omega
  exact {
    card := powBoundInProof_727 hG (addBound_6 hf.1) hM ht
    coord := fun b => ⟨up (hc b).1, up (hc b).2⟩
    ratio := fun i b => up (hr i b)
    unit := fun l => ⟨up (hu' l).1, up (hu' l).2⟩
    jac := fun I I' => ⟨up (hj I I').1, up (hj I I').2.1, up (hj I I').2.2⟩
    form := fun j b => ⟨up (hform j b).1, up (hform j b).2⟩
    sec := fun i => ⟨up (hsecImpl i).1, up (hsecImpl i).2⟩
    quot := fun I b i => hquot _ (hj I I).1 i b }

end Arithmetic.ExplicitHeights.LiftHeightTransferCondition
