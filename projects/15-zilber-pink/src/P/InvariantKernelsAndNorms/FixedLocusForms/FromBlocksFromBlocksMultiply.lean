import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ExpRightPair
import P.PureShimuraVarieties.SymplecticEmbeddings.FderivIdentityTgt
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.Zmultiples

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.hMap_24
open Matrix SiegelModularVarieties TraceFormEmbeddings
open W (aevalIff_2 matrixInProof_6 subgroupInProof_4 subgroupRingAut Pair DenMatrixCondition)
open InvariantKernel (traceLeMul TrdegOverCondition instValuationSubringMax submonoidInProof_4 submonoidEnd_2 rangeInclusion DetToRCondition SubmoduleLiftCondition isAlgebraicIff)
variable {m g g' X Y B₁ : ℕ}
section
variable {R R' : Type} [CommRing R] [CommRing R'] {ψ e e₂ A A' : FlipCondition m R} {B B' : matrixSymplecticGroup g' R} {S T : Matrix (idealMvPowerSeries_2 g) (Fin m ⊕ idealMvPowerSeries_2 g') R}
  {S' T' : Matrix (Fin m ⊕ idealMvPowerSeries_2 g') (idealMvPowerSeries_2 g) R}
variable (S S') in
def polynomialMvPolynomial : FlipCondition m R × matrixSymplecticGroup g' R →ₗ[R] matrixSymplecticGroup g R where
  toFun x := S * fromBlocks x.1 0 0 x.2 * S'
  map_add' x y := by rw [← Matrix.add_mul, ← Matrix.mul_add, fromBlocks_add]; simp
  map_smul' c x := by rw [← Matrix.smul_mul, ← Matrix.mul_smul, fromBlocks_smul]; simp
theorem inrIdentity_2 : polynomialMvPolynomial S S' (A, B) = S * fromBlocks A 0 0 B * S' := rfl
theorem mapSubMapZeroEq (f : R →+* R') : (polynomialMvPolynomial S S' (A, B)).map f = polynomialMvPolynomial (S.map f) (S'.map f) (A.map f, B.map f) := by
  simp [inrIdentity_2, Matrix.map_mul, fromBlocks_map]
variable (ψ e S S') in
abbrev repEqZero : Prop := subringInProof_4 (fromBlocks ψ 0 0 (-J (Fin g') R)) (fromBlocks e 0 0 1) S S'
variable (F : repEqZero ψ e S S') (F' : repEqZero ψ e₂ T T')
include F
theorem repEqZero.map (f : R →+* R') : repEqZero (ψ.map f) (e.map f) (S.map f) (S'.map f) := by
  simpa [fromBlocks_map, Matrix.map_neg _ (map_neg f)] using subringInProof_4.map F f
theorem mulEqAdd_24 : polynomialMvPolynomial T S' (A, B) * polynomialMvPolynomial S T' (A', B') = polynomialMvPolynomial T T' (A * e * A', B * B') := by
  simp [inrIdentity_2, F.mul, fromBlocks_multiply]
theorem traceIdentity_38 : (polynomialMvPolynomial S S' (A, B)).trace = (A * e).trace + B.trace := by simp [inrIdentity_2, F.algebraicIndependentEqZero, fromBlocks_multiply, fromBlocksEqTrace]
theorem addIffMapNeg (a : castAddInProof_2 ψ A (-A)) (b : SubringIsHomogeneousOneData B) : SubringIsHomogeneousOneData (polynomialMvPolynomial S S' (A, B)) :=
  addIff_9.1 ((F.countableLeIntermediateField F (a.fromBlocksIdentity (addIff_9.2 b))).trans (congrArg _ (map_neg (polynomialMvPolynomial S S') (A, B))))
theorem mulIff_37 : polynomialMvPolynomial S S' (A, B) = polynomialMvPolynomial S S' (A', B) ↔ e * A * e = e * A' * e := (F.ext F).trans (by simp [fromBlocks_multiply])
end
theorem fromBlocksPosDef_4 {κ ι : Type} [Fintype κ] [Fintype ι] {P : Matrix κ κ ℝ} {Q : Matrix ι ι ℝ} (a : P.PosDef) (b : Q.PosDef) :
    (fromBlocks P 0 0 Q).PosDef := .of_dotProduct_mulVec_pos (a.1.fromBlocks conjTranspose_zero b.1) fun x n => by
  rw [← Sum.elim_comp_inl_inr x] at n ⊢
  simp only [fromBlocks_mulVec, star_trivial, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
    sumElim_dotProduct_sumElim]
  by_cases c : x ∘ Sum.inl = 0
  · exact add_pos_of_nonneg_of_pos (a.posSemidef.dotProduct_mulVec_nonneg _) (b.dotProduct_mulVec_pos fun d => n (by rw [c, show x ∘ Sum.inr = 0 from d]; simp))
  · exact add_pos_of_pos_of_nonneg (a.dotProduct_mulVec_pos c) (b.posSemidef.dotProduct_mulVec_nonneg _)
variable {D : Dt} {ρ : Fin D.n → FlipCondition m ℚ} {ψ a e' e₂ : FlipCondition m ℚ} {z : FlipCondition m ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {e : Fin 2 → FlipCondition m ℚ}
  {x x' y : MatrixMvPolynomialCondition D.n ℝ} {q : ℚ} {i i' : Fin 2} {l l' : FlipCondition D.n ℚ} {S T : Matrix (idealMvPowerSeries_2 g) (Fin m ⊕ idealMvPowerSeries_2 g') ℚ}
  {S' T' : Matrix (Fin m ⊕ idealMvPowerSeries_2 g') (idealMvPowerSeries_2 g) ℚ} {σ σ' : Pt g'}
variable (ρ z S S' σ) in
def aevalIdentity_46 (x : MatrixMvPolynomialCondition D.n ℝ) : Pt g := Classical.epsilon fun τ => τ ∈ pNeEval g ∧ ofRealIdentity τ = polynomialMvPolynomial (fderivEqZero S) (fderivEqZero S') (Jy ρ z x, ofRealIdentity σ)
theorem existsMatrix_15 (d : TrdegOverCondition Y S) (d' : TrdegOverCondition Y S') : ∃ N : ℕ, 0 < N ∧ N ≤ Y * Y ∧ (∀ M : Matrix (Fin m ⊕ idealMvPowerSeries_2 g') (Fin m ⊕ idealMvPowerSeries_2 g') ℚ, Z M → Z ((N : ℚ) • (S * M * S'))) ∧
    ∀ M : matrixSymplecticGroup g ℚ, Z M → Z ((N : ℚ) • (S' * M * S)) := by
  obtain ⟨k, a, b, h⟩ := valuationIffMul.1 d
  obtain ⟨k', a', b', h'⟩ := valuationIffMul.1 d'
  refine ⟨k * k', Nat.mul_pos a a', Nat.mul_le_mul b b', fun M u => ?_, fun M u => ?_⟩
  · simpa [smul_smul, mul_comm] using (h.mul u).mul h'
  · simpa [smul_smul] using (h'.mul u).mul h
variable (R : subsemiringMvPolynomial ρ ψ a z y t e X q) (V : subringInProof ρ ψ a e' z e y q i l) (F : repEqZero ψ e' S S') (hσ : σ ∈ pNeEval g')
include R V F hσ
theorem aevalIdentityIdentity_80 (hx : x ∈ subgroupRingAut D (matrixInProof_6 l)) : aevalIdentity_46 ρ z S S' σ x ∈ pNeEval g ∧ ofRealIdentity (aevalIdentity_46 ρ z S S' σ x) = polynomialMvPolynomial (fderivEqZero S) (fderivEqZero S') (Jy ρ z x, ofRealIdentity σ) := by
  have G : repEqZero (matrixInProof_6 ψ) (matrixInProof_6 e') (fderivEqZero S) (fderivEqZero S') := F.map (Rat.castHom ℝ)
  obtain ⟨-, a1, a2, a3, -⟩ := V.mv x hx
  obtain ⟨b1Impl, -, b2Impl, -⟩ := (coefficientNormInProof_2 g').1 σ hσ
  refine Classical.epsilon_spec (SymplecticEmbeddingZilberPink.SmulOfPreconnectedSpaceTheory.evalNeZero_6 ?_ ?_)
  · rw [mulEqAdd_24 G, mul_assoc, a2.eq, ← mul_assoc, ← sq, a1, b1Impl]
    exact (map_neg (polynomialMvPolynomial _ _) (matrixInProof_6 e', 1)).trans (by rw [inrIdentity_2, G.submatrixIdentity, G.i])
  have := (fromBlocksPosDef_4 (psImpl R hx.1) b2Impl).conjTranspose_mul_mul_same (B := fderivEqZero S') fun u v c => by
    simpa [G.i] using congrArg (fderivEqZero S *ᵥ ·) c
  rwa [inrIdentity_2, ← G.q, show fromBlocks (matrixInProof_6 ψ) 0 0 (-J (Fin g') ℝ) * fromBlocks (Jy ρ z x) 0 0 (ofRealIdentity σ) * fromBlocks (matrixInProof_6 e') 0 0 1 =
    fromBlocks (matrixInProof_6 ψ * wyImpl ρ z x) 0 0 (matrixInProof_17 σ) * fromBlocks (matrixInProof_6 e') 0 0 1 by simp [fromBlocks_multiply, a3, matrixInProof_17], Matrix.mul_assoc,
    Matrix.mul_assoc, G.r, ← Matrix.mul_assoc]
theorem comapIffValuation (o : D.subsemiringDep D l ∧ l * l = 1 ∧ DenMatrixCondition Y l) (d : TrdegOverCondition Y S) (d' : TrdegOverCondition Y S') (hXLeY : X ≤ Y) {Z₁ : Set (matrixSymplecticGroup g' ℤ)}
    (s : ofRealIdentity σ ∈ Submodule.span ℝ (matrixInProof_33 '' Z₁)) (s' : ∀ A ∈ Z₁, traceLeMul A ≤ Y ∧ SubringIsHomogeneousOneData A ∧ ∀ A' ∈ Z₁, A * A' = A' * A)
    (hB : (Y + 2) ^ (2 * (m * (1 + m) + m) + 6) ≤ B₁) : submonoidEnd_2 D l (fun k => polynomialMvPolynomial S S' (ρ k, 0)) (aevalIdentity_46 ρ z S S' σ) B₁ q := by
  have p := R.pair.1
  have G : repEqZero (matrixInProof_6 ψ) (matrixInProof_6 e') (fderivEqZero S) (fderivEqZero S') := F.map (Rat.castHom ℝ)
  have r : ∀ v, rangeInclusion D (fun k => polynomialMvPolynomial S S' (ρ k, 0)) v = polynomialMvPolynomial (fderivEqZero S) (fderivEqZero S') (elimCard_3 ρ v, 0) := fun v => by
    rw [elimCard_3, ← LinearMap.inl_apply (R := ℝ), map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, map_smul]; exact congrArg _ ((mapSubMapZeroEq (Rat.castHom ℝ)).trans (by rw [Matrix.map_zero _ (map_zero _)]; rfl))
  have eeImpl : matrixInProof_6 e' * matrixInProof_6 e' = matrixInProof_6 e' := (matrixIdentity_125 _ _).symm.trans (congrArg matrixInProof_6 V.id.1)
  have r2 : ∀ v, aevalIff_2 l v = v → (rangeInclusion D (fun k => polynomialMvPolynomial S S' (ρ k, 0)) v ^ 2).trace = (elimCard_3 ρ v ^ 2 * matrixInProof_6 e').trace := fun v f => by
    rw [r, sq, mulEqAdd_24 G, traceIdentity_38 G, mul_zero, trace_zero, add_zero, mul_assoc, mul_assoc, (V.mvPolynomialNeAeval v f).eq, ← mul_assoc (matrixInProof_6 e'), eeImpl,
      ← (V.mvPolynomialNeAeval v f).eq, sq, mul_assoc]
  generalize hk : 2 * (m * (1 + m) + m) = k at hB
  have b1Impl : Y * Y * Y ≤ (Y + 2) ^ (k + 6) ∧ Y ≤ (Y + 2) ^ (k + 6) ∧ (Y * Y) ^ 2 * ((Y + 2) ^ k + Y) ≤ (Y + 2) ^ (k + 6) := by
    have u : 0 < (Y + 2) ^ k := by positivity
    have w : (Y * Y) ^ 2 ≤ (Y + 2) ^ 4 := by rw [← sq, ← pow_mul]; exact Nat.pow_le_pow_left (by omega) _
    refine ⟨le_trans (by nlinarith) (Nat.pow_le_pow_right (i := 3) (by omega) (by omega)),
      le_trans (by omega) (Nat.le_self_pow (by omega) _), (Nat.mul_le_mul w (show _ ≤ (Y + 2) ^ k * (Y + 2) ^ 2 by nlinarith)).trans_eq (by ring)⟩
  replace b1Impl := And.intro (b1Impl.1.trans hB) (And.intro (b1Impl.2.1.trans hB) (b1Impl.2.2.trans hB))
  obtain ⟨N, n0, n1, n2Impl, -⟩ := existsMatrix_15 d d'
  have matrixInProof_62 : ∀ j, Z (a ^ j) := fun j => by
    obtain ⟨c, u, v, w⟩ := valuationIffMul.1 R.den.2.2.2.1
    rw [le_antisymm v u, Nat.cast_one, one_smul] at w
    induction j with
    | zero => exact z1Impl
    | succ j ih => exact pow_succ a j ▸ ih.mul w
  let U : Set (matrixSymplecticGroup g ℤ) := {A | ∃ b ∈ Algebra.adjoin ℚ {a}, ∃ c ∈ insert 0 Z₁, castAddInProof_2 ψ b (-b) ∧ (-b * b * e').trace ≤ (X + 2) ^ k ∧
    zeroLocusGt A = (N : ℚ) • polynomialMvPolynomial S S' (b, zeroLocusGt c)}
  have re : ∀ {A b c}, zeroLocusGt A = (N : ℚ) • polynomialMvPolynomial S S' (b, zeroLocusGt c) → matrixInProof_33 A = (N : ℝ) • polynomialMvPolynomial (fderivEqZero S) (fderivEqZero S') (matrixInProof_6 b, matrixInProof_33 c) := fun {A b c} w => by
    have u : ∀ {g} (A : matrixSymplecticGroup g ℤ), matrixInProof_33 A = fderivEqZero (zeroLocusGt A) := fun A => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
    rw [u, u, w]
    exact (Matrix.ext fun _ _ => Rat.cast_mul _ _ : _ = ((N : ℚ) : ℝ) • fderivEqZero _).trans (congrArg₂ _ (Rat.cast_natCast N) (mapSubMapZeroEq _))
  have gen : ∀ b ∈ Algebra.adjoin ℚ {a}, ∀ c ∈ insert 0 Z₁, Z b → castAddInProof_2 ψ b (-b) → (-b * b * e').trace ≤ (X + 2) ^ k →
      polynomialMvPolynomial (fderivEqZero S) (fderivEqZero S') (matrixInProof_6 b, matrixInProof_33 c) ∈ Submodule.span ℝ (matrixInProof_33 '' U) := fun b u c v w j o =>
    let ⟨A, h⟩ := (n2Impl _ (w.fromBlocksIdentity (zzImpl c))).ex
    (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 n0.ne')).1 (Submodule.subset_span ⟨A, ⟨b, u, c, v, j, o, h⟩, re h⟩)
  have s0 : ∀ c ∈ insert 0 Z₁, traceLeMul c ≤ Y ∧ SubringIsHomogeneousOneData (zeroLocusGt c) ∧ ∀ c' ∈ insert 0 Z₁, c * c' = c' * c := by
    rintro c (rfl | u)
    · simp [traceLeMul, SubringIsHomogeneousOneData]
    refine ⟨(s' c u).1, ?_, Set.forall_mem_insert.2 ⟨by simp, (s' c u).2.2⟩⟩
    rw [SubringIsHomogeneousOneData, ← map_J _ (Int.castRingHom ℚ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _),
      (s' c u).2.1, Matrix.map_zero _ (map_zero _)]
  refine ⟨⟨o.1, o.2.1, submoduleMatrixNoethLe o.2.2 b1Impl.2.1, fun j => submoduleMatrixNoethLe (mulEqAdd_9 (mulEqAdd_9 d (fromBlocksInProof_4 (submoduleMatrixNoethLe (R.den.1 j) hXLeY) fun _ _ => zero_mem _)) d')
    b1Impl.1, R.totalDegreeEqTrace.1⟩, fun v v' f f' => ⟨r v ▸ addIffMapNeg G (matrixElimCard p v) (by simp [SubringIsHomogeneousOneData]), ?_⟩, ⟨polynomialMvPolynomial (fderivEqZero S) (fderivEqZero S') (z, ofRealIdentity σ), U, ?_, ?_,
      fun x hx => ⟨(aevalIdentityIdentity_80 R V F hσ hx).1, by rw [(aevalIdentityIdentity_80 R V F hσ hx).2, r, ← map_smul, ← map_add]; simp [Jy]⟩⟩, fun x hx v f =>
    ⟨fun u => (r2 v f).trans ((V.mv x hx).2.2.2.2 v u f), fun u => ?_⟩⟩
  · rw [r, r, r, mulEqAdd_24 G, mulEqAdd_24 G, ← map_sub, Prod.mk_sub_mk, sub_self, mulIff_37 G, elimCardIdentity p, (V.mvPolynomialNeAeval v f).eq, (V.mvPolynomialNeAeval v' f').eq,
      mul_assoc _ (elimCard_3 ρ v), mul_assoc _ (elimCard_3 ρ v'), ← mul_sub, ← mul_assoc, eeImpl]
  · rw [← Prod.fst_add_snd (z, ofRealIdentity σ), map_add]
    refine add_mem ((Submodule.span_le (p := .comap (polynomialMvPolynomial (fderivEqZero S) (fderivEqZero S') ∘ₗ .inl ℝ _ _) (.span ℝ (matrixInProof_33 '' U)))).2 ?_ (zMemSubmodule R))
      ((Submodule.span_le (p := .comap (polynomialMvPolynomial (fderivEqZero S) (fderivEqZero S') ∘ₗ .inr ℝ _ _) (.span ℝ (matrixInProof_33 '' U)))).2 ?_ s)
    · rintro _ ⟨j, u, v, rfl⟩
      have := gen (a ^ j) (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) j) 0 (.inl rfl) (matrixInProof_62 j)
        (v.neg_pow a ▸ (addIff_9.2 p.cm.2.2.1).pow j) (v.neg_pow a ▸ hk ▸ traceLePow R V u)
      rwa [matrixIdentity_81, map_pow, show matrixInProof_33 (0 : matrixSymplecticGroup g' ℤ) = 0 from Matrix.map_zero _ Int.cast_zero] at this
    · rintro _ ⟨c, u, rfl⟩
      have := gen 0 (zero_mem _) c (.inr u) (fun _ _ => zero_mem _) (by simp [castAddInProof_2]) (by simp; positivity)
      rwa [matrixIdentity_81, map_zero] at this
  · rintro A ⟨b, u, c, v, j, o, h⟩
    have be := mulIdentity_34 V.id.2.2.1.symm u
    have sp := addIffMapNeg F j (s0 c v).2.1
    refine ⟨Int.cast_le (R := ℚ).1 ?_, injectiveMatrix ?_, ?_, fun v f => ?_⟩
    · have w : (-zeroLocusGt c * zeroLocusGt c).trace ≤ Y := by
        rw [← traceIdentity_10 (addIff_9.2 (s0 c v).2.1), mapNegAddMonoidHomEq, eq_intCast]; exact_mod_cast (s0 c v).1
      rw [← eq_intCast (Int.castRingHom ℚ), ← mapNegAddMonoidHomEq, show A.map _ = _ from h, powIdentity_252, traceIdentity_10 (addIff_9.2 sp), ← map_neg, Prod.neg_mk,
        mulEqAdd_24 F, traceIdentity_38 F, mul_assoc (-b), be, ← mul_assoc, mul_assoc _ e', V.id.1]
      refine (mul_le_mul_of_nonneg_left (add_le_add o w) (sq_nonneg _)).trans ?_
      exact_mod_cast (Nat.mul_le_mul (Nat.pow_le_pow_left n1 2) (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) k) Y)).trans b1Impl.2.2
    · rw [zeroLocusGt, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, map_J, transpose_map, show A.map _ = _ from h, transpose_smul,
        smul_mul_assoc, mul_smul_comm, ← smul_add, sp, smul_zero, zeroLocusGt, Matrix.map_zero _ (map_zero _)]
    · rintro A' ⟨b', u', c', v', -, -, h'⟩
      refine injectiveMatrix (Matrix.map_mul.trans (.trans ?_ Matrix.map_mul.symm))
      rw [show A.map _ = _ from h, show A'.map _ = _ from h', smul_mul_smul_comm, smul_mul_smul_comm, mulEqAdd_24 F, mulEqAdd_24 F, ← Matrix.map_mul,
        ← Matrix.map_mul, (s0 c v).2.2 c' v', ← be, ← mulIdentity_34 V.id.2.2.1.symm u', mul_assoc, mul_assoc,
        mulIdentity_34 (mulIdentity_34 rfl u).symm u']
    have : Commute (matrixInProof_6 b) (elimCard_3 ρ v) := Commute.sum_right _ _ _ fun k _ => Commute.smul_right
      (Commute.map (mulIdentity_34 (p.lie k k).2.2.symm u).symm matrixInProof_82) _
    rw [re h, r, smul_mul_assoc, mul_smul_comm, mulEqAdd_24 G, mulEqAdd_24 G, mul_zero, zero_mul, (V.mvPolynomialNeAeval v f).eq, ← matrixIdentity_125, ← be, matrixIdentity_125,
      mul_assoc, mul_assoc, this.eq]
  have c : Commute (elimCard_3 ρ v) (elimCard_3 ρ x) := (sub_eq_zero.1 ((elimCardIdentity p x v).symm.trans (by rw [u, castInProof_3, map_zero]))).symm
  have := zMemRange (psImpl R hx.1) (psImpl R hx.1) (commuteInProof_3 p (commuteElimCard p v) c).eq (matrixElimCard p v) eeImpl V.id.2.1.r ((V.mv x hx).2.2.1.smul_right _).exp_right
  have w := singleEqProdIdentity R hx.1 v
  rw [L.matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, u, mulVec_zero, smul_zero, add_zero] at w
  rw [neg_mul, neg_mul, trace_neg, trace_neg] at this
  rw [r2 v f, sq]
  exact (this.trans w).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hXLeY.trans b1Impl.2.1)) (Bc.valueNonneg_24 hx.1 v))
theorem matrixIdentity_177 (V' : subringInProof ρ ψ a e₂ z e y q i' l') (F' : repEqZero ψ e₂ T T') (hσ' : σ' ∈ pNeEval g') (hx : x ∈ subgroupRingAut D (matrixInProof_6 l)) (hx' : x' ∈ subgroupRingAut D (matrixInProof_6 l'))
    (d : TrdegOverCondition Y T) (d' : TrdegOverCondition Y S') {φ φ' φ''} (b : TrdegOverCondition Y φ) (o : φ' * φ = fromBlocks e' 0 0 1) (u : fromBlocks e₂ 0 0 1 * φ = φ)
    (v : φ * fromBlocks e' 0 0 1 = φ) (c : fderivEqZero φ * fromBlocks (Jy ρ z x) 0 0 (ofRealIdentity σ) = fromBlocks (Jy ρ z x') 0 0 (ofRealIdentity σ') * fderivEqZero φ)
    (j : castAddInProof_2 (fromBlocks ψ 0 0 (-J (Fin g') ℚ)) φ φ'') (w : (φ'' * φ).trace ≤ Y) (hB : (Y + 2) ^ 3 ≤ B₁) :
    DetToRCondition B₁ (aevalIdentity_46 ρ z S S' σ x) (aevalIdentity_46 ρ z T T' σ' x') (T * φ * S') := by
  refine ⟨(isUnit_det_of_left_inverse (B := S * φ' * T') (by rw [F'.mul, mul_assoc φ', u, o, F.submatrixIdentity, F.i])).ne_zero,
    submoduleMatrixNoethLe (mulEqAdd_9 (mulEqAdd_9 d b) d') (le_trans (by nlinarith) hB), ?_, ?_⟩
  · rw [F.traceLeMul F' j, mul_assoc φ'', u, mul_assoc, v]
    exact w.trans (Nat.cast_le.2 ((le_trans (by omega) (Nat.le_self_pow (by omega) _)).trans hB))
  rw [(aevalIdentityIdentity_80 R V F hσ hx).2, (aevalIdentityIdentity_80 R V' F' hσ' hx').2, inrIdentity_2, inrIdentity_2, show toR (T * φ * S') = fderivEqZero T * fderivEqZero φ * fderivEqZero S' by
    rw [← Matrix.map_mul, ← Matrix.map_mul]; rfl, (subringInProof_4.map F _).mul, (subringInProof_4.map F' _).mul, ← Matrix.map_mul (L := φ), v, c,
    mul_assoc _ _ (fderivEqZero φ), ← Matrix.map_mul, u]

end PureShimura.FixedLocusForms.hMap_24
