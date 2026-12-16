import P.PureShimuraBounds.ZariskiClosureBounds.MkLeftInjectiveMapUnitsInv
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.ExplicitInequalities
import P.SpecialClosureComplexity.HilbertFunctionBounds.AddGtAevalIdentity
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.FiniteLengthLeLead
set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.EffectiveWitnesses.EvalMonomialProdPUnitTheory
def valuationLePow {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def evalGt_3 {X : Prop} {α β : Type} {P : α → β → Prop} (_ : X → ∃ a b, P a b) := P
open PureShimura PureShimura.PadicFrobenius PureShimura.PowerSeriesExpansions PureShimura.PowerSeriesExpansions.CNeZeroMemConsTheory PureShimura.PowerSeriesExpansions.TorFiniteLengthLeTheory PureShimura.SpecialClosureComplexity.expAevalIdentity AckLeAckLtAckRightTheory Finset Matrix
open Module (finrank)

open NumberField Height IntermediateField in
theorem constantZeroNumberField_2 (r : ℕ) : valuationLePow (fun h : SpecialClosureComplexity.IntermediateFieldFiniteDimensional_8 => h r) (r + 2) := fun k x B f constantZeroImpl h => by
  have : NumberField k := { to_finiteDimensional := f }
  have a : ∀ i, mulHeight₁ (⟨x i, (h i).1⟩ : k) ≤ Real.exp (finrank ℚ k * B) := fun i => by
    obtain ⟨d, d0, c⟩ := (h i).2
    have := IntermediateField.adjoin.finiteDimensional (K := k) (c d (.inl rfl)).1.tower_top
    have := NumberField.of_module_finite k k⟮d⟯
    rw [Real.exp_nat_mul]
    exact heightLogHeight (algebraMap k⟮d⟯ ℂ) (d := IntermediateField.AdjoinSimple.gen k d) (fun w => d0 (congrArg Subtype.val w)) c
  choose s s0 s1 s2 using fun i => exists_nat_le_mulHeight₁ (⟨x i, (h i).1⟩ : k)
  have D0Impl : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have b : ∀ t : ℕ, t ≤ 2 ^ r → t * (finrank ℚ k * B) ≤ (finrank ℚ k + B + 2) ^ (r + 2) := fun t c => by
    rw [pow_add]
    exact mul_le_mul ((show (t : ℝ) ≤ 2 ^ r by exact_mod_cast c).trans (pow_le_pow_left₀ zero_le_two (by linarith) r))
      (by nlinarith [mul_nonneg D0Impl constantZeroImpl]) (by positivity) (by positivity)
  refine ⟨∏ i, s i, prod_pos fun i _ => Nat.pos_of_ne_zero (s0 i), ?_, fun i => ⟨?_, fun σ => ?_⟩⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (s0 i)]
    refine (sum_le_card_nsmul _ _ _ fun i _ => (Real.log_le_iff_le_exp (Nat.cast_pos.2 (Nat.pos_of_ne_zero (s0 i)))).2
      ((s1 i).trans (a i))).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact b r Nat.lt_two_pow_self.le
  · have := map_isIntegral_int (algebraMap k ℂ) (s2 i)
    rw [map_mul, map_natCast] at this
    rw [← prod_erase_mul _ _ (mem_univ i), Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul this
  · exact (normLeMulHeight (σ.toRingHom.comp (algebraMap k ℂ)) ⟨x i, (h i).1⟩).trans ((a i).trans (Real.exp_le_exp.2
      (by simpa only [Nat.cast_one, one_mul] using b 1 Nat.one_le_two_pow)))

theorem addGt_90 (n : ℕ) : valuationLePow (fun h : FiniteDimensionalNumberField_2 => h n) (n * n + n + 4 + (2 * (n + 2) + 3)) := fun k X b fd hX hb => by
  obtain ⟨s, s0, s1, s2⟩ := constantZeroNumberField_2 n k b X fd (by linarith) fun i => ⟨(hb i).1, (hb i).2.imp fun d e => ⟨e.1, by
    rintro _ (rfl | rfl)
    exacts [e.2.1, e.2.2]⟩⟩
  obtain ⟨r, existsNumberFieldFinrank, tendstoGtAtTop, r1, r2, addBound⟩ := LieSubtypeCondition.subStrictBound (fun L _ _ => existsCountableFinBasis) k b s fd hX (fun i => (hb i).1) s0 s1 s2
  exact ⟨r, existsNumberFieldFinrank, tendstoGtAtTop, r1, r2, fun p v => addBound p v.ν v.σ v.sumLeMul v.hp.1 (v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt)))
    fun a => (v.fr a).2⟩

theorem powGt_59 (d J : ℕ) : valuationLePow (fun h : MatrixConditionSubringCondition => h d J) ((2 * d + 2 * (J + 1) ^ d + 6) * ((J + 1) ^ d + 1)) := fun X τ φ P a b e g i j => by
  let m : MonomialOrder (Fin d) := .degLex
  have dg : ∀ {μ ν}, m.toSyn μ < m.toSyn ν → μ.degree ≤ ν.degree := fun k => Finsupp.DegLex.monotone_degree (MonomialOrder.degLex_lt_iff.1 k).le
  have f : ∀ ν, {μ | m.toSyn μ < m.toSyn ν}.Finite := fun ν => (Finsupp.finite_of_degree_le ν.degree).subset fun μ => dg
  have c : ∀ ν : Fin d →₀ ℕ, ν.degree ≤ J → (f ν).toFinset.card ≤ (J + 1) ^ d := fun ν l => (card_le_card_of_injOn
    (t := Fintype.piFinset fun _ => range (J + 1)) (fun μ i => μ i) (fun μ k => mem_coe.2 (Fintype.mem_piFinset.2 fun i => mem_range_succ_iff.2
      ((Finsupp.le_degree i μ).trans ((dg ((f ν).mem_toFinset.1 k)).trans l)))) DFunLike.coe_injective.injOn).trans_eq (by simp)
  have u : ∀ {x : ℂ} {k l : ℕ}, k ≤ l → addSubgroupInProof_12 (X ^ k).exp x → addSubgroupInProof_12 (X ^ l).exp x := fun l h =>
    h.mono (Real.exp_le_exp.2 (pow_le_pow_right₀ (by linarith) l))
  have lt : ∀ μ ν, m.toSyn μ < m.toSyn ν → (f μ).toFinset.card + 1 ≤ (f ν).toFinset.card := fun μ ν k => card_lt_card
    (Set.Finite.toFinset_ssubset_toFinset.2 ⟨fun _ z => lt_trans z k, fun z => lt_irrefl (m.toSyn μ) (z k)⟩)
  generalize (J + 1) ^ d = M at c ⊢
  have all : ∀ ν : Fin d →₀ ℕ, ν.degree ≤ J → addSubgroupInProof_12 (X ^ ((2 * d + 2 * M + 6) * ((f ν).toFinset.card + 1))).exp (φ.coeff ν) := fun ν => by
    induction ν using (InvImage.wf m.toSyn wellFounded_lt).induction with
    | _ ν ih =>
      intro l
      obtain ⟨F, subfieldInProof_4, hcoordEach, NumberFieldLamCondition⟩ := polynomialIdentity_2 (B := (X ^ ((2 * d + 2 * M + 6) * (f ν).toFinset.card + 1)).exp) m ν _ (fun _ => (f ν).mem_toFinset) b g
        (fun l => u (k := 1) (Nat.le_add_left 1 _) (by rw [pow_one]; exact i l)) (fun μ k => have k := (f ν).mem_toFinset.1 k
          u (Nat.le_add_right_of_le (Nat.mul_le_mul_left _ (lt μ ν k))) (ih μ k ((dg k).trans l))) j
      refine u ?_ ((CNeZeroMemConsTheory.lead _ F _ subfieldInProof_4 hcoordEach NumberFieldLamCondition).mono (ackBound a e (cardBound_8 le_rfl)))
      have := c ν l
      rw [Fintype.card_option, Fintype.card_fin, mul_add_one]
      omega
  exact fun ν l => u (Nat.mul_le_mul_left _ (Nat.succ_le_succ (c ν l))) (all ν l)

section
variable {σ : Type} [Fintype σ] {R n a : ℕ} {P Q : MvPolynomial σ ℚ} (b : ContainsSpecialLinearImpl R) (c : Fintype.card σ ≤ R)
include b
omit [Fintype σ] in
theorem linearMapAddApply (h : matrixInProof_9 (finrankEqSubmodule^[a] R) P) (k : matrixInProof_9 (finrankEqSubmodule^[a] R) Q) : matrixInProof_9 (finrankEqSubmodule^[4 + a] R) (P + Q) := by
  have := matrixMonomial (s := univ) (f := ![P, Q]) ((K.P.starIdentity b (k := 2)).trans (xLePow_2 a R)) fun i _ => by fin_cases i; exacts [h, k]
  rwa [Fin.sum_univ_two, ← Function.iterate_add_apply] at this
include c
theorem forallFinTwoSignIdentityMap (h : matrixInProof_9 (finrankEqSubmodule^[a] R) P) (k : matrixInProof_9 (finrankEqSubmodule^[a] R) Q) : matrixInProof_9 (finrankEqSubmodule^[8 + a] R) (P * Q) := by
  rw [Function.iterate_add_apply]; exact matrixInProof_99 (c.trans (xLePow_2 a R)) h k ((K.P.starIdentity b).trans (xLePow_2 a R))
theorem matrixInProof_857 {ι : Type} [Fintype ι] (l : Fintype.card ι ≤ R) {f g : ι → MvPolynomial σ ℚ} (h : ∀ i, matrixInProof_9 (finrankEqSubmodule^[a] R) (f i))
    (k : ∀ i, matrixInProof_9 (finrankEqSubmodule^[a] R) (g i)) : matrixInProof_9 (finrankEqSubmodule^[4 + (8 + a)] R) (∑ i, f i * g i) := by
  rw [Function.iterate_add_apply]; exact matrixMonomial (l.trans (xLePow_2 _ R)) fun i _ => forallFinTwoSignIdentityMap b c (h i) (k i)
theorem matrixGtMvPolynomial_4 {l r : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l) (s : MatrixDerivationCondition H.L R) (z : Fin r → σ) (w : List (Fin n × Fin r)) (i j : Fin n) :
    matrixInProof_9 (finrankEqSubmodule^[12 * w.length + 28] R) (derivMemW H w (fun r => MvPolynomial.X (R := ℚ) (z r)) i j) := by
  have o := K.P.starIdentity b (k := 1)
  have n1 := (Fintype.card_fin n).trans_le s.1
  have u : ∀ {P : MvPolynomial σ ℚ} (k) {l}, matrixInProof_9 (finrankEqSubmodule^[k] R) P → k ≤ l → matrixInProof_9 (finrankEqSubmodule^[l] R) P := fun _ _ h l => matrixInProof_46 h (powBoundInProof_27 l R)
  have e : ∀ i j, matrixInProof_9 R ((1 : FlipCondition n (MvPolynomial σ ℚ)) i j) := fun i j => by
    rw [one_apply]
    split_ifs
    exacts [matrixMvPolynomial_4 (subringInProof_14 (c := 1) (by simpa using o) o), by simpa using matrixMvPolynomial_4 (σ := σ) (subringCard (K := ℚ) o)]
  induction w generalizing i j with
  | nil => exact u 0 (e i j) (by omega)
  | cons p w ih =>
    have E : ∀ i j, matrixInProof_9 R (ad H.L (MvPolynomial σ ℚ) (Pi.single p.1 1) i j) := fun i j => by
      simpa [FrobeniusMatrices.sumIdentity_18, Pi.single_apply] using matrixMvPolynomial_4 (σ := σ) (subringInProof_14 (K := ℚ) (s.2 p.1 i j) o)
    have t : Ring.inverse (2 : MvPolynomial σ ℚ) = MvPolynomial.C (((2 : ℤ) : ℚ)⁻¹) := Ring.inverse_unit
      (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero))
    refine u _ (matrixInProof_857 (a := 12 * w.length + 28) b c n1 (fun j => u 28 ?_ (by omega)) fun i => ih i j) (by rw [List.length_cons]; omega)
    have x := matrixMvPolynomial_2 (K := ℚ) o (z p.2)
    show matrixInProof_9 _ (PureShimura.ChevalleyGroups.x H p.1 (MvPolynomial.X (z p.2)) i j)
    rw [PureShimura.ChevalleyGroups.x, t, sq, sq]
    exact linearMapAddApply (a := 24) b (u _ (linearMapAddApply (a := 8) b (u 0 (e i j) (by omega)) (forallFinTwoSignIdentityMap (a := 0) b c x (E i j))) (by omega)) (forallFinTwoSignIdentityMap (a := 16) b c
      (forallFinTwoSignIdentityMap (a := 8) b c (u 0 (matrixMvPolynomial_4 (subringFderivIdentity (subringInProof_14 (by simpa using K.P.starIdentity b (k := 2)) o))) (by omega)) (forallFinTwoSignIdentityMap (a := 0) b c x x))
      (u _ (matrixInProof_857 (a := 0) b c n1 (E i) fun i => E i j) (by omega)))
end

open MvPolynomial in
theorem isRegularIff (sl : NumberFieldCardCondition_11) (ι n : Type) [Fintype ι] [Fintype n] {R : ℕ} (b : ContainsSpecialLinearImpl R) (c : Fintype.card ((ι × n × n) ⊕ n) ≤ R)
    (k : IntermediateField ℚ ℂ) (E : ℝ) (L : ι → Matrix n n ℂ) [FiniteDimensional ℚ k] (e : 2 ≤ E) (h : ∀ l i j, addSubgroupInProof_12 E.exp (L l i j))
    (g : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) :
    ∃ M : Matrix n n ℂ, (∀ i j, M i j ∈ k ∧ addSubgroupInProof_12 (E ^ A 3 (A 1 R)).exp (M i j)) ∧ (∀ l, L l * M = 0) ∧ ∀ z, (∀ l, L l *ᵥ z = 0) → M *ᵥ z = z := by
  classical
  have o := K.P.starIdentity b (k := 1)
  have c' := (Fintype.card_sum).ge.trans c
  have l := rBound_3 1 R
  have hc := fun (I : Set n) (j : n) => sl (ι × n × n) n (A 1 R)
    (Set.range (fun q : ι × n => ∑ r, X (.inl (q.1, q.2, r)) * X (.inr r)) ∪ (fun i => X (.inr i) - if i = j then 1 else 0) '' I) (containsSpecialLinear_6 b 1)
    (by omega) (by omega) (by
      rintro _ (⟨q, rfl⟩ | ⟨i, -, rfl⟩)
      · exact matrixInProof_46 (matrixInProof_857 (a := 0) b c (by omega) (fun _ => matrixMvPolynomial_2 o _) fun _ => matrixMvPolynomial_2 o _) (powBoundUnfold (k := 4 + (8 + 0)) b)
      beta_reduce
      split_ifs
      · rw [sub_eq_add_neg, show (-1 : MvPolynomial ((ι × n × n) ⊕ n) ℚ) = C ((-1 : ℤ) : ℚ) by simp]
        exact matrixInProof_46 (linearMapAddApply (a := 0) b (matrixMvPolynomial_2 o _) (matrixMvPolynomial_4 (subringInProof_14 (by simpa using o) o))) (powBoundUnfold (k := 4 + 0) b)
      · rw [sub_zero]; exact matrixMvPolynomial_2 (o.trans l) _)
  obtain ⟨I, SubDegCondition, countInProof⟩ := matrixEqSpan (⨅ l, LinearMap.ker (L l).mulVecLin)
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply] at SubDegCondition countInProof
  have u : ∀ v v', (∀ l, L l *ᵥ v = 0) → (∀ l, L l *ᵥ v' = 0) → (∀ i ∈ I, v i = v' i) → v = v' := fun v v' a b d =>
    sub_eq_zero.1 (SubDegCondition _ (fun l => by rw [mulVec_sub, a, b, sub_zero]) fun i m => sub_eq_zero.2 (d i m))
  have : ∀ j, ∃ v : n → ℂ, (∀ i, addSubgroupInProof_12 (E ^ A 3 (A 1 R)).exp (v i)) ∧ (∀ l, L l *ᵥ v = 0) ∧ ∀ i ∈ I, v i = if i = j then 1 else 0 := fun j => by
    have q : ∀ v : n → ℂ, (∀ f ∈ Set.range (fun q : ι × n => ∑ r, X (R := ℚ) (.inl (q.1, q.2, r)) * X (.inr r)) ∪
        (fun i => X (.inr i) - if i = j then 1 else 0) '' I, aeval (Sum.elim (fun q : ι × n × n => L q.1 q.2.1 q.2.2) v) f = 0) ↔
          (∀ l, L l *ᵥ v = 0) ∧ ∀ i ∈ I, v i = if i = j then 1 else 0 := fun v => by
      simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_range, Set.forall_mem_image]
      simp [funext_iff, mulVec, dotProduct, sub_eq_zero, apply_ite (aeval _)]
    obtain ⟨z, _, -, -, -, z1Impl, z2Impl⟩ := hc I j (fun q => L q.1 q.2.1 q.2.2) (.adjoin ℚ (Set.range _)) E
      (IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨q, rfl⟩; exact (h q.1 q.2.1 q.2.2).vanishingIdealIff)) e
      (fun q => ⟨IntermediateField.subset_adjoin ℚ _ ⟨q, rfl⟩, h _ _ _⟩) ((countInProof _).imp fun v => (q v).2)
    exact ⟨z, fun i => (z1Impl i).2, (q z).1 z2Impl⟩
  choose v v1 v2 v3 using this
  have m : ∀ l, L l * of (fun i j => v j i) = 0 := fun l => Matrix.ext fun i j => congrFun (v2 j l) i
  refine ⟨of fun i j => v j i, fun i j => ⟨sumCongrDotProductSmulEq (fun L _ _ => existsCountableFinBasis) k (v1 j i).vanishingIdealIff fun σ s => congrFun (u _ _ (g σ s _ (v2 j)) (v2 j) fun i m => ?_) i,
    v1 j i⟩, m, fun z a =>
      u _ _ (fun l => by rw [mulVec_mulVec, m, zero_mulVec]) a fun i m => by simp [mulVec, dotProduct, v3 _ i m]⟩
  simp [v3 j i m, apply_ite σ]

theorem evalGtBound (sl : NumberFieldCardCondition_11) (s : submoduleInProof_7) {R₀ : ℕ} (b₀ : ContainsSpecialLinearImpl R₀) (smImpl : MatrixDerivationCondition s.H.L R₀) : ∃ c ≤ A 15 R₀, ∃ r ≤ A 9 R₀, evalGt_3 (fun h : NumberFieldValuationSubringCondition => h s) c r := by
  classical
  obtain ⟨c₀, c0, -, submoduleInProof_59⟩ := (subalgebraInProof_2.localResolutionDataNeZero ⟨(ack_mono_right 6).iterate 9, fun _ => le_rfl⟩).subgroupInProof_55 _ _ s.H s.hH.1 R₀ b₀ smImpl
  obtain ⟨c₁, -, pderivGt⟩ := PureShimura.ChevalleyGroups.genSubmodule _ _ s.H s.hH.1
  have ok : ∀ c, PureShimura.ChevalleyGroups.SubringLamCondition c (⊤ : Subring ℂ) := fun c => ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have R := (pderivGt ⊤ ℂ ⊤ (ok _)).2
  have reindexFromBlocks := containsSpecialLinear_6 b₀ 9
  have traceEnd := containsSpecialLinear_6 reindexFromBlocks 1
  have hDepthEqBy := smImpl.1.trans (rBound_3 9 R₀)
  have tb : A 9 R₀ * A 9 R₀ * (A 9 R₀ * A 9 R₀) ≤ A 1 (A 9 R₀) := (mulLeMax (mulLeMax le_rfl le_rfl) (mulLeMax le_rfl le_rfl)).trans (powBoundUnfold (k := 2) reindexFromBlocks)
  have subgroupZMod_6 : MatrixDerivationCondition s.H.L (A 1 (A 9 R₀)) := ⟨hDepthEqBy.trans (rBound_3 _ _), fun i j k => (smImpl.2 i j k).trans (Nat.cast_le.2 ((rBound_3 9 _).trans (rBound_3 1 _)))⟩
  have a1 : A 3 (A 1 (A 1 (A 9 R₀))) * A 3 (A 1 (A 1 (A 9 R₀))) ≤ A 15 R₀ :=
    ((mulLeMax le_rfl le_rfl).trans (powBoundUnfold (k := 1) (containsSpecialLinear_6 (containsSpecialLinear_6 traceEnd 1) 3))).trans_eq (by simp only [addIdentity_4])
  refine ⟨_, a1, c₀, c0, fun k X L Λ q m fd hX hL g f e => ?_⟩
  clear a1
  change c₀ ≤ A 9 R₀ at c0
  generalize A 9 R₀ = S at *
  have t1 : 4 * (S * S) ≤ A 1 S ∧ 99 * S ≤ S * S ∧ s.s.N * s.s.N ≤ S * S ∧ 99 ≤ S := by
    unfold ContainsSpecialLinearImpl at reindexFromBlocks
    exact ⟨le_trans (Nat.mul_le_mul_right _ (by nlinarith)) tb, Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul hDepthEqBy hDepthEqBy, by omega⟩
  clear tb
  generalize A 1 S = T' at *
  have locInProof_64 := rBound_3 1 T'
  have a0 : 0 < A 3 (A 1 T') := K.P.starIdentity (containsSpecialLinear_6 (containsSpecialLinear_6 traceEnd 1) 3)
  have cd : Fintype.card ((Fin s.s.N × Fin s.s.N) ⊕ Fin c₀) ≤ T' := by simp; omega
  have hc := fun (w : List (Fin s.s.N × Fin c₀)) J (l : w.length ≤ c₀) => sl _ _ _ (subalgebraInProof_9 s.H s.μ w J) (containsSpecialLinear_6 traceEnd 1) (by simp; omega) (by simp; omega) (by
    rintro _ ⟨i, j, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact matrixInProof_46 (matrixGtMvPolynomial_4 traceEnd cd s.H subgroupZMod_6 Sum.inr w i j) (powBoundInProof_211 (by omega))
    · exact matrixInProof_46 (matrixInProof_857 traceEnd cd (by simp; omega) (matrixGtMvPolynomial_4 traceEnd cd s.H subgroupZMod_6 Sum.inr w i) fun i => matrixMvPolynomial_2 ((K.P.starIdentity traceEnd).trans (xLePow_2 _ _)) _) (powBoundInProof_211 (by omega)))
  obtain ⟨M, m1, prodEqMul, maxLeMaxRightMap⟩ := isRegularIff sl (Fin 2) (Fin s.s.N) traceEnd (by simp; omega) k X L hX hL g
  obtain ⟨u, u1, primrecGtUnpair, t, wittVector, u4⟩ := submoduleInProof_59 ⊤ ℂ ⊤ 1 trivial (ok _) 0 q m (by rwa [PureShimura.ChevalleyGroups.singleIdentity_10, PureShimura.ChevalleyGroups.singleIdentity_10, one_mul, mul_one])
  obtain ⟨⟨d, d0, rfl⟩, T⟩ := tor s.H (fun i k => (R.2 i k).2.2.1) wittVector
  obtain ⟨u', v1, v2, v3⟩ := T u fun p k => (primrecGtUnpair p k).1
  obtain ⟨w, z, rfl⟩ := comapDistinct u' (v1.trans_le u1)
  rw [v3, List.map_map] at u4
  rw [List.length_map] at v1
  have finsuppStrictBound : ∀ p ∈ w, s.H.wt p.1 ≠ 0 := fun p k => v2 _ (List.mem_map_of_mem k)
  have existsCastSubmatrix : ∀ a, a ∈ continuousLinearMapProj_3 s Λ ↔ a ∈ Submodule.pi {i | s.H.wt i ∉ Λ} fun _ => (⊥ : Submodule ℂ ℂ) := fun a =>
    forall_congr' fun i => not_imp_comm
  obtain ⟨b, k', k1Impl, k2Impl, k3, k4, k5⟩ := hc w {i | s.H.wt i ∉ Λ} (v1.trans_le u1) (fun q => M q.1 q.2) k _ fd
    (hX.trans (le_self_pow₀ (by linarith) a0.ne')) (fun q => m1 _ _) ⟨z, (subalgebraIffMul _ _ _ _ _ _).2
      ⟨fun i j h => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans ((congrFun₂ u4 i j).symm.trans (f i j h)))).resolve_left (d0 i),
        fun i h j => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans (by
          rw [← mul_assoc, show diagonal d * derivMemW s.H w z = q from u4.symm]
          exact (existsCastSubmatrix _).1 ((e fun r => M r j).2 fun l => funext fun r => congrFun₂ (prodEqMul l) r j) i h))).resolve_left (d0 i)⟩⟩
  rw [subalgebraIffMul] at k5
  have bkImpl : ∀ v, (∀ l, L l *ᵥ v = 0) → derivMemW s.H w b *ᵥ v ∈ continuousLinearMapProj_3 s Λ := fun v h => (existsCastSubmatrix _).2 fun i a => by
    rw [← maxLeMaxRightMap v h, mulVec_mulVec]
    exact (Submodule.mem_bot ℂ).2 (Finset.sum_eq_zero (s := .univ) fun j _ => mul_eq_zero_of_left (k5.2 i a j) (v j))
  refine ⟨k', b, k1Impl, k2Impl, k3.trans (Nat.mul_le_mul_right _ (Nat.le_mul_self _)),
    fun i => ⟨(k4 i).1, addSubgroupInProof_12.mono (k4 i).2 (Real.exp_le_exp.2 (by
      rw [← pow_mul]; exact pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_left (Nat.cast_nonneg _)) _))⟩,
    _, prodMemSubmodule _ w finsuppStrictBound _ b fun i => Subring.subset_closure ⟨i, rfl⟩, k5.1, fun v => ⟨fun h => (e v).1 ((existsCastSubmatrix _).2 (wMembership_12 (R.1 q m).1.1
      (R.1 _ (prodMemSubmodule _ w finsuppStrictBound ⊤ b fun _ => trivial)).1.1 _ (fun v a => (existsCastSubmatrix _).1 (bkImpl v ((e v).1 ((existsCastSubmatrix _).2 a)))) v ((existsCastSubmatrix _).1 h))), bkImpl v⟩⟩
end PureShimuraBounds.EffectiveWitnesses.EvalMonomialProdPUnitTheory
