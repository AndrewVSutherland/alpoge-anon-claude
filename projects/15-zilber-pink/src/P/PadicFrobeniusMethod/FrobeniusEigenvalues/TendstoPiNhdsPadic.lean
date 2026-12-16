import P.PureShimuraVarieties.SymplecticEmbeddings.FreeAlgebraN
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubgroupZModModelCondition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PowSubOneMulLagrange
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.PureShimuraVarieties.AdelicGaloisAction.DenMapMulVec

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.A
open Matrix Finset Filter Topology PureShimura.SpecialPointFrobenius PureShimura.L
open E (snocLast)
open SubgroupZModCondition (Eqv)

variable {l n m : ℕ} [hl : Fact l.Prime]
section
variable {u u' : ℕ → FlipCondition n ℤ} {g g' X : FlipCondition n ℚ_[l]}
abbrev isHomogeneousDvdCastRingHom (l : ℕ) [Fact l.Prime] (A : Matrix (Fin n) (Fin m) ℤ) : Matrix (Fin n) (Fin m) ℚ_[l] := A.map (Int.castRingHom _)
abbrev polynomialMvPolynomial_3 (R : Type) [Field R] [CharZero R] (a : MatrixMvPolynomialCondition n ℚ) : MatrixMvPolynomialCondition n R := fun i => a i
theorem normLeHouse {a : ℤ} {k : ℕ} (h : ((l ^ k : ℕ) : ℤ) ∣ a) : ‖(a : ℚ_[l])‖ ≤ ((l : ℝ) ^ k)⁻¹ := by
  simpa using (Padic.norm_int_le_pow_iff_dvd a k).2 (by simpa using h)
theorem tendstoGtAtTop : Tendsto (fun k : ℕ => ((l : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hl.out.one_lt)).inv_tendsto_atTop
theorem prodEqZero (k : ℕ) : 0 < l ^ k := pow_pos hl.out.pos k
theorem tendstoGtAtTop_2 {a b : ℕ → ℤ} {c : ℚ_[l]} (h : ∀ k, ((l ^ k : ℕ) : ℤ) ∣ a k - b k) (t : Tendsto (fun k => (a k : ℚ_[l])) atTop (𝓝 c)) :
    Tendsto (fun k => (b k : ℚ_[l])) atTop (𝓝 c) := by
  simpa using t.sub (squeeze_zero_norm (fun k => normLeHouse (h k)) tendstoGtAtTop)
def TotalDegreeValuationSubringCondition_2 (u : ℕ → FlipCondition n ℤ) (g : FlipCondition n ℚ_[l]) : Prop := Tendsto (fun k => isHomogeneousDvdCastRingHom l (u (l ^ k))) atTop (𝓝 g)
theorem TotalDegreeValuationSubringCondition_2.continuousAtGt (t : TotalDegreeValuationSubringCondition_2 u g) (h : ∀ N, 0 < N → expSym N (u N) (u' N)) : TotalDegreeValuationSubringCondition_2 u' g := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
  tendstoGtAtTop_2 (fun k => h _ (prodEqZero k) i j) (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j)
theorem TotalDegreeValuationSubringCondition_2.mul (t : TotalDegreeValuationSubringCondition_2 u g) (t' : TotalDegreeValuationSubringCondition_2 u' g') : TotalDegreeValuationSubringCondition_2 (fun N => u N * u' N) (g * g') := (Tendsto.mul t t').congr fun _ => Matrix.map_mul.symm
theorem TotalDegreeValuationSubringCondition_2.valuationStrictBound (t : TotalDegreeValuationSubringCondition_2 u g) {a : MatrixMvPolynomialCondition n ℤ} {b : ℕ → MatrixMvPolynomialCondition n ℤ} (h : ∀ k i, ((l ^ k : ℕ) : ℤ) ∣ (u (l ^ k) *ᵥ a - b k) i) :
    Tendsto (fun k => polynomialMvPolynomial_3 ℚ_[l] (zeroLocusGt (b k))) atTop (𝓝 (g *ᵥ polynomialMvPolynomial_3 _ (zeroLocusGt a))) := tendsto_pi_nhds.2 fun i =>
  (tendstoGtAtTop_2 (fun k => h k i) ((tendsto_pi_nhds.1 (((continuous_id.matrix_mulVec continuous_const).tendsto g).comp t) i).congr fun k => by
    simp [mulVec, dotProduct, zeroLocusGt, polynomialMvPolynomial_3])).congr fun _ => (Rat.cast_intCast _).symm
theorem TotalDegreeValuationSubringCondition_2.int (t : TotalDegreeValuationSubringCondition_2 u g) (i j : Fin n) : ‖g i j‖ ≤ 1 :=
  le_of_tendsto' (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j).norm fun _ => Padic.norm_int_le_one _
theorem tendstoPiNhdsTendstoIffNormSub (h : subfieldInProof_3 u g) : TotalDegreeValuationSubringCondition_2 u g := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => (norm_sub_rev _ _).trans_le (h k i j)) tendstoGtAtTop)
theorem TotalDegreeValuationSubringCondition_2.comapAlgebraMap_2 (t : TotalDegreeValuationSubringCondition_2 u g) {ψ : ℕ → FlipCondition n ℚ} (h : ∀ k, ∃ q, l.Coprime q ∧ Eqv q (l ^ k) (ψ k) (SubgroupZModCondition.isAlgebraicIff (u (l ^ k)))) :
    Tendsto (fun k => (ψ k).map (Rat.castHom ℚ_[l])) atTop (𝓝 g) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
  simpa using (squeeze_zero_norm (f := fun k => (ψ k i j - u (l ^ k) i j : ℚ_[l])) (fun k => by
    obtain ⟨q, c, s, A, e⟩ := h k
    have := normLeHouse (l := l) (dvd_mul_right ((l ^ k : ℕ) : ℤ) (A i j))
    replace e := congrArg (Rat.cast : ℚ → ℚ_[l]) (congrFun (congrFun e i) j)
    simp only [SubgroupZModCondition.isAlgebraicIff, Matrix.smul_apply, Matrix.sub_apply, map_apply, smul_eq_mul] at e
    push_cast at e this
    rwa [← e, norm_mul, norm_pow, Padic.norm_natCast_eq_one_iff.2 c, one_pow, one_mul] at this) tendstoGtAtTop).add
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j)
section
variable (c : ∀ N N', 0 < N' → N ∣ N' → expSym N (u N) (u N'))
include c
theorem zModIdentity {k k' : ℕ} (a : k ≤ k') (i j : Fin n) : ‖(u (l ^ k') i j - u (l ^ k) i j : ℚ_[l])‖ ≤ ((l : ℝ) ^ k)⁻¹ := by
  simpa [norm_sub_rev] using normLeHouse (c _ _ (prodEqZero k') (pow_dvd_pow l a) i j)
theorem TotalDegreeValuationSubringCondition_2.mvPolynomialIffHyperfilter (t : TotalDegreeValuationSubringCondition_2 u g) : subfieldInProof_3 u g := fun k i j => le_of_tendsto
  ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j).sub_const _).norm (eventually_atTop.2 ⟨k, fun _ a => zModIdentity c a i j⟩)
theorem existsCauchySeqTendstoOfComplete : ∃ g : FlipCondition n ℚ_[l], TotalDegreeValuationSubringCondition_2 u g := by
  choose g h using fun i j => cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun k => (u (l ^ k) i j : ℚ_[l])) _
    (fun _ _ a => (dist_eq_norm' _ _).trans_le (zModIdentity c a i j)) tendstoGtAtTop)
  exact ⟨of g, tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (h i)⟩
end
theorem normLeMul_2 {r s : ℝ} (h : ∀ i j, ‖g i j‖ ≤ r) (h' : ∀ i j, ‖g' i j‖ ≤ s) (i j : Fin n) : ‖(g * g') i j‖ ≤ r * s :=
  have tendstoGtAtTop := (norm_nonneg _).trans (h i j)
  (congrArg norm mul_apply).trans_le (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg tendstoGtAtTop ((norm_nonneg _).trans (h' i j))) fun c _ => (norm_mul _ _).trans_le (mul_le_mul (h i c) (h' c j) (norm_nonneg _) tendstoGtAtTop))
theorem submoduleInProof_436 {a a' : FlipCondition n ℚ_[l]} (h : submoduleInProof_23 g X) (e : a * a' = 1) (i : ∀ i j, ‖a i j‖ ≤ 1) (i' : ∀ i j, ‖a' i j‖ ≤ 1) :
    submoduleInProof_23 (a * g * a') (a * X * a') := by
  have s : a * g * a' - 1 = a * (g - 1) * a' := by rw [mul_sub, sub_mul, mul_one, e]
  refine ⟨fun x y => s ▸ (normLeMul_2 (normLeMul_2 i h.1) i' x y).trans_eq (by ring), ((h.2.mul_left a).mul_right a').congr_fun fun k => ?_⟩
  rw [s, mul_smul_comm, smul_mul_assoc]
  exact congrArg _ (Units.conj_pow ⟨a, a', e, mul_eq_one_comm.1 e⟩ _ _)
def matrixInProof_16 {F : Type} [NormedField F] (l : ℕ) (g X : FlipCondition n F) : Prop :=
  Tendsto (fun k : ℕ => ((l : F) ^ k)⁻¹ • (g ^ l ^ k - 1)) atTop (𝓝 X)
theorem matrixInProof_16.map {F : Type} [NormedField F] (h : matrixInProof_16 l g X) {J : ℚ_[l] →+* F} (c : Continuous J) : matrixInProof_16 l (g.map J) (X.map J) :=
  (((continuous_id.matrix_map c).tendsto X).comp h).congr fun k => by
    rw [← J.mapMatrix_apply, ← map_pow, ← map_one J.mapMatrix, ← map_sub]
    exact Matrix.ext fun i j => by simp
theorem matrixInProof_16.int {g' X' : FlipCondition m ℚ_[l]} (h : matrixInProof_16 l g X) (h' : matrixInProof_16 l g' X') {B : Matrix (Fin m) (Fin n) ℚ_[l]} {W : Submodule ℚ_[l] (MatrixMvPolynomialCondition n ℚ_[l])}
    (e : ∀ a ∈ W, g *ᵥ a ∈ W ∧ g' *ᵥ B *ᵥ a = B *ᵥ g *ᵥ a) {a : MatrixMvPolynomialCondition n ℚ_[l]} (w : a ∈ W) : X *ᵥ a ∈ W ∧ X' *ᵥ B *ᵥ a = B *ᵥ X *ᵥ a := by
  have p : ∀ k : ℕ, g ^ k *ᵥ a ∈ W ∧ g' ^ k *ᵥ B *ᵥ a = B *ᵥ g ^ k *ᵥ a := fun k => by
    induction k with
    | zero => simpa using w
    | succ k ih => simp only [pow_succ', ← mulVec_mulVec, ih.2]; exact e _ ih.1
  have t := ((continuous_id.matrix_mulVec (continuous_const (y := a))).tendsto X).comp h
  refine ⟨W.closed_of_finiteDimensional.mem_of_tendsto t (.of_forall fun k => ?_), tendsto_nhds_unique
    (((continuous_id.matrix_mulVec continuous_const).tendsto X').comp h')
    ((((continuous_const.matrix_mulVec continuous_id).tendsto _).comp t).congr fun k => ?_)⟩ <;>
    simp only [Function.comp, id, smul_mulVec, sub_mulVec, one_mulVec, mulVec_smul, mulVec_sub, (p _).2]
  exact W.smul_mem _ (sub_mem (p _).1 w)
theorem matrixInProof_16.aevalElim (h : matrixInProof_16 l g X) {a : MatrixMvPolynomialCondition n ℚ_[l]} (e : g *ᵥ a = a) : X *ᵥ a = 0 := by
  simpa using ((show matrixInProof_16 l (1 : FlipCondition n ℚ_[l]) 0 by simp [matrixInProof_16]).int h (B := 1) (W := LinearMap.eqLocus g.mulVecLin LinearMap.id)
    (fun a e => by simpa using e) e).2
def aevalIdentity_2 (l : ℕ) [Fact l.Prime] (U : CoeffConstantZeroCondition n) : Submodule ℚ_[l] (MatrixMvPolynomialCondition n ℚ_[l]) := .span _ (polynomialMvPolynomial_3 _ '' U)
theorem submoduleLeW {U : CoeffConstantZeroCondition n} {W : Submodule ℚ_[l] (MatrixMvPolynomialCondition n ℚ_[l])} (h : ∀ a, zeroLocusGt a ∈ U → polynomialMvPolynomial_3 _ (zeroLocusGt a) ∈ W) : aevalIdentity_2 l U ≤ W :=
  Submodule.span_le.2 (Set.forall_mem_image.2 fun a m => by
    obtain ⟨d, A, -, d0, e, -⟩ := AdelicGaloisAction.existsElimInl a a
    have := h A (e ▸ U.smul_mem _ m)
    rwa [e, show polynomialMvPolynomial_3 ℚ_[l] ((d : ℚ) • a) = (d : ℚ_[l]) • polynomialMvPolynomial_3 _ a from funext fun i => by simp [polynomialMvPolynomial_3],
      W.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne')] at this)
theorem TotalDegreeValuationSubringCondition_2.aevalIff_3 (t : TotalDegreeValuationSubringCondition_2 u g) {U : CoeffConstantZeroCondition n} (h : SupportMonomialCondition u U U) : ∀ a ∈ aevalIdentity_2 l U, g *ᵥ a ∈ aevalIdentity_2 l U :=
  submoduleLeW (W := (aevalIdentity_2 l U).comap g.mulVecLin) fun a m => by
    choose b b1Impl b2Impl using fun k => h _ (prodEqZero (l := l) k) a m
    exact (aevalIdentity_2 l U).closed_of_finiteDimensional.mem_of_tendsto (t.valuationStrictBound b2Impl) (.of_forall fun k => Submodule.subset_span ⟨_, b1Impl k, rfl⟩)
theorem integralBoundMembership_8 (j : ℚ_[l] →+* ℂ) {U : CoeffConstantZeroCondition n} {a : MatrixMvPolynomialCondition n ℚ_[l]} (h : a ∈ aevalIdentity_2 l U) : j ∘ a ∈ integralBound U := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨a, h, rfl⟩ := h; exact Submodule.subset_span ⟨a, h, funext fun i => (map_ratCast j _).symm⟩
  | zero => exact (funext fun _ => map_zero j : j ∘ (0 : MatrixMvPolynomialCondition n ℚ_[l]) = 0) ▸ zero_mem _
  | add a b _ _ x y => exact (funext fun _ => map_add j _ _ : j ∘ (a + b) = j ∘ a + j ∘ b) ▸ add_mem x y
  | smul c a _ x => exact (funext fun _ => map_mul j _ _ : j ∘ (c • a) = j c • j ∘ a) ▸ Submodule.smul_mem _ _ x
end
omit hl in
theorem subIff_2 {R S : Type} [CommRing R] [CommRing S] {L : LieLattice n} (φ : R →+* S) (x : MatrixMvPolynomialCondition n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
omit hl in
theorem mapMulVecFIffEq {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A : Matrix (Fin m) (Fin n) R) (x : MatrixMvPolynomialCondition n R) :
    φ ∘ (A *ᵥ x) = A.map φ *ᵥ (φ ∘ x) := funext fun i => φ.map_mulVec A x i
theorem fIff (j : ℚ_[l] →+* ℂ) (a : MatrixMvPolynomialCondition n ℚ) : j ∘ polynomialMvPolynomial_3 _ a = polynomialMvPolynomial_3 ℂ a := funext fun _ => map_ratCast j _

variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (y : MatrixMvPolynomialCondition D.n ℝ) {σ σ' : valuationSubringArithmeticAction} {g g' X : FlipCondition D.n ℚ_[l]} {x x' : MatrixMvPolynomialCondition D.n ℚ_[l]} {k k' : snocLast}
def AbsNatAbsMaxNoIndexClass (σ : valuationSubringArithmeticAction) (g : FlipCondition D.n ℚ_[l]) : Prop := ∃ u, C.SrcTgtCoreConditionToRData σ y y u ∧ TotalDegreeValuationSubringCondition_2 u g
def subgroupInProof_3 (σ : valuationSubringArithmeticAction) (g : FlipCondition D.n ℚ_[l]) (x : MatrixMvPolynomialCondition D.n ℚ_[l]) : Prop := AbsNatAbsMaxNoIndexClass C y σ g ∧ submoduleInProof_23 g (ad D.L _ x)
variable {C y}
theorem canonicalHeightsLeDegree {P : valuationSubringInProof l} {W : subringInProof_5 D.n ℂ} : canonicalHeights_2 C k y P ≤ W ↔ ∀ σ g x, submoduleMatrix_2 k σ → subgroupInProof_3 C y σ g x → P.j ∘ x ∈ W := Submodule.span_le.trans
  ⟨fun h σ g x f ⟨⟨u, m, t⟩, e⟩ => h ⟨u, g, x, ⟨σ, f, m⟩, t.mvPolynomialIffHyperfilter (C.wf _ _ _ _ m).2.2.2.1, e, rfl⟩,
    fun h _ ⟨u, g, x, ⟨σ, f, m⟩, t, e, z⟩ => z ▸ h σ g x f ⟨⟨u, m, tendstoPiNhdsTendstoIffNormSub t⟩, e⟩⟩
theorem AbsNatAbsMaxNoIndexClass.mul : AbsNatAbsMaxNoIndexClass C y σ g → AbsNatAbsMaxNoIndexClass C y σ' g' → AbsNatAbsMaxNoIndexClass C y (σ * σ') (g * g') := fun ⟨_, m, t⟩ ⟨_, m', t'⟩ =>
  ⟨_, C.mul _ _ _ _ _ _ _ m' m, t.mul t'⟩
theorem AbsNatAbsMaxNoIndexClass.pow (h : AbsNatAbsMaxNoIndexClass C y σ g) (m : ℕ) : AbsNatAbsMaxNoIndexClass C y (σ ^ (m + 1)) (g ^ (m + 1)) := by
  induction m with
  | zero => rwa [zero_add, pow_one, pow_one]
  | succ m ih => rw [pow_succ, pow_succ g]; exact ih.mul h
theorem AbsNatAbsMaxNoIndexClass.fderivIdentity : AbsNatAbsMaxNoIndexClass C y σ g → ∃ g', AbsNatAbsMaxNoIndexClass C y σ⁻¹ g' ∧ g * g' = 1 := fun ⟨u, m, t⟩ => by
  obtain ⟨u', m', e⟩ := C.inv _ _ _ _ m
  obtain ⟨g', t'⟩ := existsCauchySeqTendstoOfComplete (l := l) (C.wf _ _ _ _ m').2.2.2.1
  exact ⟨g', ⟨u', m', t'⟩, mul_eq_one_comm.1 (tendsto_nhds_unique ((t'.mul t).continuousAtGt (u' := fun _ => 1) e)
    (tendsto_const_nhds.congr fun _ => (Matrix.map_one _ (map_zero _) (map_one _)).symm))⟩
theorem AbsNatAbsMaxNoIndexClass.mvPolynomialIsHomogeneous_2 : AbsNatAbsMaxNoIndexClass C y σ g → MvPolynomialIsHomogeneousCondition D.L g := fun ⟨u, m, t⟩ x => by
  refine submoduleLeW (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft _ g ∘ₗ matrixInProof_14 D.L _)
    (LinearMap.mulRight _ g ∘ₗ matrixInProof_14 D.L _ ∘ₗ g.mulVecLin)) (fun a _ => ?_) (submoduleIff_3.2 fun _ => trivial)
  have e : ∀ a, isHomogeneousDvdCastRingHom l (ad D.L ℤ a) = ad D.L _ (polynomialMvPolynomial_3 ℚ_[l] (zeroLocusGt a)) := fun a =>
    (subIff_2 _ a).trans (congrArg _ (funext fun _ => (Rat.cast_intCast _).symm))
  exact tendsto_nhds_unique ((t.mul (u' := fun _ => ad D.L ℤ a) (tendsto_const_nhds.congr fun _ => (e a).symm)).continuousAtGt fun N p =>
    ((C.wf _ _ _ _ m).2.2.2.2 N p a).1) (TotalDegreeValuationSubringCondition_2.mul (u := fun N => ad D.L ℤ (u N *ᵥ a))
      ((((matrixInProof_14 D.L ℚ_[l]).continuous_of_finiteDimensional.tendsto _).comp (t.valuationStrictBound fun k i => by
        rw [sub_self]; exact dvd_zero _)).congr fun k => (e _).symm) t)
theorem AbsNatAbsMaxNoIndexClass.aevalEqU (t1 : CoreConditionSpanInsertCondition) : AbsNatAbsMaxNoIndexClass C y σ g → ∀ a ∈ D.cenImpl (D.subDep y), g *ᵥ polynomialMvPolynomial_3 _ a = polynomialMvPolynomial_3 _ a := fun ⟨u, m, t⟩ a h =>
  submoduleLeW (W := LinearMap.eqLocus g.mulVecLin LinearMap.id) (fun a h => tendsto_nhds_unique (t.valuationStrictBound (b := fun _ => a) fun k i =>
    t1 D C σ y u m a (submoduleIff_4.1 (submoduleMembership h) y (subDep_2 (C.wf _ _ _ _ m).1).2.2) _ i (prodEqZero k)) tendsto_const_nhds)
    (Submodule.subset_span ⟨a, h, rfl⟩)
variable (logLeNatAbs : EncArrCondition) (P : valuationSubringInProof l)
include logLeNatAbs P
theorem ringHomEqSupport {g X : FlipCondition n ℚ_[l]} (h : submoduleInProof_23 g X) : matrixInProof_16 l g X := ((logLeNatAbs l _ P.j).2.1 g X h).2.2
theorem deep (univPiFinset : AdelicGaloisAction.ArithmeticActionSpanBoundCondition) (fin : MvPolynomialEvalCondition_4) (h : C.subalgebraInProof k y) : ∃ E : snocLast, FiniteDimensional ℚ E ∧ k ≤ E ∧ ∀ σ, submoduleMatrix_2 E σ →
    ∃ (g : FlipCondition D.n ℚ_[l]) (x : _), subgroupInProof_3 C y σ g x := by
  obtain ⟨E, _, hE⟩ := (fin D C k y h _ (prodEqZero (l := l) 2)).2
  have := h.2.1
  refine ⟨k ⊔ E, inferInstance, le_sup_left, fun σ f => ?_⟩
  obtain ⟨u, m⟩ := (univPiFinset D C k y h).2.1 σ fun a x => f a (le_sup_left (b := E) x)
  obtain ⟨g, t⟩ := existsCauchySeqTendstoOfComplete (l := l) (C.wf _ _ _ _ m).2.2.2.1
  obtain ⟨X, e⟩ := (logLeNatAbs l _ P.j).1 g fun i j => (congrArg _ (by simp [one_apply])).trans_le ((Padic.nonarchimedean _ _).trans
    (max_le (t.mvPolynomialIffHyperfilter (C.wf _ _ _ _ m).2.2.2.1 2 i j) (normLeHouse (hE σ u (fun a x => f a (le_sup_right (a := k) x)) m i j))))
  have d := ringHomEqSupport logLeNatAbs P e
  obtain ⟨x, rfl⟩ := existsIsUnitTraceLinearMap (TorCondition.xMemPts h.1) (δ := X) fun a => by
    have z := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := l))).smul d).add_const 1
    rw [zero_smul, zero_add] at z
    refine (mul_one _).symm.trans (tendsto_nhds_unique ((((matrixInProof_14 D.L ℚ_[l] ∘ₗ toLin'.toLinearMap.flip a
      ).continuous_of_finiteDimensional.tendsto X).comp d).mul z) (((d.mul_const _).sub (d.const_mul _)).congr fun s => ?_))
    obtain ⟨r, x⟩ := Nat.exists_eq_succ_of_ne_zero (prodEqZero (l := l) s).ne'
    have := (AbsNatAbsMaxNoIndexClass.pow ⟨u, m, t⟩ r).mvPolynomialIsHomogeneous_2 a
    rw [← show l ^ s = r + 1 from x] at this
    rw [smul_inv_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)), sub_add_cancel]
    change _ = ad D.L _ ((_ • _) *ᵥ a) * _
    rw [smul_mulVec, sub_mulVec, one_mulVec, matrixMapSmulEq, subIdentity, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul (ad _ _ _),
      ← this]
    exact congrArg _ (by noncomm_ring)
  exact ⟨g, x, ⟨u, m, t⟩, e⟩
theorem canonicalHeightsIdentity_8 (a : k ≤ k') [FiniteDimensional ℚ k'] : canonicalHeights_2 C k' y P = canonicalHeights_2 C k y P := by
  obtain ⟨_ | N, inlInr_2, hN⟩ := submoduleMatrixPos k'
  · exact inlInr_2.false.elim
  refine (canonicalHeightsLeDegree.2 fun σ g x f => canonicalHeightsLeDegree.1 le_rfl σ g x fun b m => f b (a m)).antisymm (canonicalHeightsLeDegree.2 fun σ g x _ h => ?_)
  have := canonicalHeightsLeDegree.1 (le_refl (canonicalHeights_2 C k' y P)) _ _ (((N + 1 : ℕ) : ℚ_[l]) • x) (hN σ) ⟨h.1.pow N, by
    rw [matrixMapSmulEq, Nat.cast_smul_eq_nsmul]; exact ((logLeNatAbs l _ P.j).2.1 _ _ h.2).2.1 _⟩
  rwa [show P.j ∘ (((N + 1 : ℕ) : ℚ_[l]) • x) = ((N + 1 : ℕ) : ℂ) • P.j ∘ x from funext fun i => by simp,
    Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 inlInr_2.ne')] at this
theorem lieSub_12 : Lie.Sub D.L (canonicalHeights_2 C k y P) := fun a ha b hb => by
  rw [Lie.colIdentity, mulVecDotProductEq, neg_mem_iff]
  refine (canonicalHeightsLeDegree (W := (canonicalHeights_2 C k y P).comap (ad D.L ℂ b).mulVecLin)).2 (fun σ g x f h => ?_) ha
  rw [Submodule.mem_comap, mulVecLin_apply, mulVecDotProductEq, neg_mem_iff, ← subIff_2]
  obtain ⟨g', h', e⟩ := h.1.fderivIdentity
  have st : ∀ b ∈ canonicalHeights_2 C k y P, g.map P.j *ᵥ b ∈ canonicalHeights_2 C k y P :=
    (canonicalHeightsLeDegree (W := (canonicalHeights_2 C k y P).comap (g.map P.j).mulVecLin)).2 fun τ c z f' w => (mapMulVecFIffEq P.j g z ▸ canonicalHeightsLeDegree.1 le_rfl _ _ _
      ((rangeIdentity_2 k).mul_mem ((rangeIdentity_2 k).mul_mem f f') ((rangeIdentity_2 k).inv_mem f)) ⟨(h.1.mul w.1).mul h', h.1.mvPolynomialIsHomogeneous_2.singleIdentity_3 e z ▸
        submoduleInProof_436 w.2 e h.1.choose_spec.2.int h'.choose_spec.2.int⟩ : g.map P.j *ᵥ _ ∈ _)
  have := ((logLeNatAbs l _ P.j).2.1 _ _ h.2).1.ge (Algebra.self_mem_adjoin_singleton _ _)
  generalize ad D.L _ x = X at this
  induction this using Algebra.adjoin_induction generalizing b with
  | mem _ z => exact z ▸ st b hb
  | algebraMap r => rw [algebraMap_eq_diagonal, diagonal_map (map_zero _)]; exact (congrArg (· ∈ canonicalHeights_2 C k y P)
      (funext fun i => mulVec_diagonal (fun _ => P.j r) b i)).mpr (Submodule.smul_mem _ (P.j r) hb)
  | add _ _ _ _ p q => rw [Matrix.map_add _ (map_add _), add_mulVec]; exact add_mem (p b hb) (q b hb)
  | mul _ _ _ _ p q => rw [Matrix.map_mul, ← mulVec_mulVec]; exact p _ (q b hb)

end PureShimura.BinaryPolynomialImpl.A
