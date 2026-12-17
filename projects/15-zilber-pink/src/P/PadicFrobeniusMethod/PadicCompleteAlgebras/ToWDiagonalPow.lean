import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.EToSubring
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.ToEPad

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.subringInProof_3
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices Dt
open ChevalleyGroups.Decompositions (logBound_4 subMemSubmodule)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank Over DisjointRenamingCondition isAlgebraicIff)
variable {p : ℕ} (v : matrixInProof_3.valuationSubringInProof p)
theorem mulEqOne_34 {z : ℤ} (c : IsCoprime z p) : ∃ w ∈ v.V, w * z = 1 := by
  obtain ⟨r, s, t⟩ := c.map (Int.castRingHom v.V)
  obtain ⟨w, q⟩ := (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one t).resolve_right fun q =>
    v.lt.ne (by simpa using (v.V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_right q)))).exists_left_inv
  exact ⟨w, w.2, by simpa using congrArg v.V.subtype q⟩
theorem isUnitIffEval {w : ℂ} (h : w ∈ v.V) : w * p ≠ 1 := fun q => by
  have := congrArg v.V.valuation q
  rw [map_mul, map_one] at this
  exact ((mul_le_of_le_one_left' ((v.V.valuation_le_one_iff w).2 h)).trans_lt v.lt).ne this
theorem denDivisibility_2 {x : ℚ} (h : (x : ℂ) ∈ v.V) : ¬ p ∣ x.den := fun ⟨r, e⟩ => by
  obtain ⟨w, m, q⟩ := mulEqOne_34 v (z := x.num) (Int.isCoprime_iff_gcd_eq_one.2 (Nat.Coprime.coprime_dvd_right ⟨r, e⟩ x.reduced))
  have : (x.num : ℂ) = x * (p * r) := by
    have := x.mul_den_eq_num
    rw [e] at this
    exact_mod_cast this.symm
  exact isUnitIffEval v (mul_mem (mul_mem m h) (natCast_mem _ r)) (by rw [← q, this]; ring)
theorem isUnitComap {F : Type} [Field F] (f : F →+* ℂ) (d : ℕ) (c : d.Coprime p) : IsUnit (d : (v.V.comap f).toSubring) := by
  obtain ⟨w, m, q⟩ := mulEqOne_34 v (Nat.isCoprime_iff_coprime.2 c)
  rw [Int.cast_natCast, ← map_natCast f] at q
  exact IsUnit.of_mul_eq_one ⟨(d : F)⁻¹, show f _ ∈ v.V by rwa [map_inv₀, inv_eq_of_mul_eq_one_left q]⟩
    (Subtype.ext (by simpa using mul_inv_cancel₀ (a := (d : F)) fun z => by simp [z] at q))
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {α α' β : FlipCondition D.n ℚ} {d j N : ℕ}
theorem subalgebraInProof_98 (h : DenEqvCondition D D d α) : subalgebraInProof v.V ((d : ℂ) • idealEqFinrank α) := fun a b => by
  obtain ⟨Z, z⟩ := (addIff_2.1 h).2.2.2.2.1
  have z' : (Z a b : ℂ) = d * α a b := by exact_mod_cast (congrFun₂ z a b : (Z a b : ℚ) = d * α a b)
  exact (z' ▸ intCast_mem v.V (Z a b) : (d : ℂ) * α a b ∈ v.V)
theorem submoduleSystemSubalgebra : PIntegralAutomorphism D p α → subalgebraInProof v.V (idealEqFinrank α) := fun ⟨d, c, h⟩ => by
  obtain ⟨w, m, q⟩ := mulEqOne_34 v (Nat.isCoprime_iff_coprime.2 c)
  have := (subalgebraInProof_98 v h).smul m
  rwa [smul_smul, ← Int.cast_natCast, q, one_smul] at this
theorem submoduleSystem_8 : PIntegralAutomorphism D p α → PIntegralAutomorphism D p α⁻¹ := fun ⟨d, c, h⟩ => ⟨d, c, addIff h⟩
theorem submoduleSystem_4 : PIntegralAutomorphism D p α → PIntegralAutomorphism D p β → PIntegralAutomorphism D p (α * β) := fun ⟨_, c, h⟩ ⟨_, c', h'⟩ => ⟨_, c.mul_left c', mulApplyOfRealAdd h h'⟩
theorem submoduleSystem_13 {γ} (h : γ ∈ D.subMembership N) : PIntegralAutomorphism D p (algebraMapIffMul γ) := ⟨1, Nat.coprime_one_left p, subMembershipAddIff h⟩
variable [Fact p.Prime]
theorem valuationBound_7 (j : ℕ) : (p : ℂ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 mvPolynomialIsHomogeneous.ne_zero)
theorem existsCoprime (h : DenEqvCondition D D d α) (k : matrixInProof_10 p α ∈ existsSingle D p 3) (u : subalgebraInProof v.V (((p ^ j : ℕ) : ℂ) • idealEqFinrank α)) (u' : subalgebraInProof v.V (((p ^ j : ℕ) : ℂ) • idealEqFinrank α⁻¹)) :
    DenEqvCondition D D (p ^ j) α := by
  have t : ∀ α : FlipCondition D.n ℚ, (∀ q, PosLinMonLinData q 1 (matrixInProof_10 p α)) → subalgebraInProof v.V (((p ^ j : ℕ) : ℂ) • idealEqFinrank α) → ∃ A, isAlgebraicIff A = ((p ^ j : ℕ) : ℚ) • α := fun α i u =>
    isIntegralIffPolynomial.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
      by_cases z : l = p
      · exact denDivisibility_2 v (by simpa using u a b) (z ▸ ld)
      · refine denDivisibility (q := ⟨⟨l, pl⟩, z⟩) ?_ ld
        rw [Rat.cast_mul, Rat.cast_natCast, norm_mul]
        exact mul_le_one₀ (normLeHouse _ _) (norm_nonneg _) (i _ a b)
  obtain ⟨-, a, b, c, -⟩ := addIff_2.1 h
  exact addIff_2.2 ⟨pow_pos mvPolynomialIsHomogeneous.pos _, a, b, c, t _ (fun _ => existsSingleNormNonneg k) u, t _ (fun q => matrixIdentity_45 (p := p) h ▸ iffSubZeroCastOne.1 k.2.2 q) u'⟩

variable (e : padicAlgCl D 𝒞 p)
abbrev submoduleInProof_59 : e.W →+* ℂ := e.w.V.subtype.comp e.ι
def subfieldInProof_4 : Subfield ℂ := e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)
variable {e} {g g' : FlipCondition e.s.N ℂ} {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {S : Matrix (Fin D.n) (Fin e.s.N) e.W}
theorem submoduleToEquiv (h : DenEqvCondition D D d α) (o : DisjointRenamingCondition e.w D α) : DisjointRenamingCondition e.w D α⁻¹ := fun x c => by
  have := o _ (valueEqZero_259 (addIff h) c)
  rwa [mulVec_mulVec, mulEqOne_7 h, one_mulVec, Iff.comm] at this
theorem subalgebraInProof_225 {a b : Type} (x : Matrix a b e.W) : subalgebraInProof e.w.V (padicIntDistinct e x) := fun _ _ => (e.ι _).2
theorem injectiveInProof_11 {a b : Type} {x y : Matrix a b e.W} (h : padicIntDistinct e x = padicIntDistinct e y) : x = y :=
  Matrix.ext fun i j => injectiveInProof_9 _ (Subtype.ext (congrFun₂ h i j))
theorem oneIdentity_28 : padicIntDistinct e (1 : submoduleSystemCoprime e) = 1 := map_one (submoduleInProof_59 e).mapMatrix
theorem powIdentity_1068 (x : submoduleSystemCoprime e) (j : ℕ) : padicIntDistinct e (x ^ j) = padicIntDistinct e x ^ j := map_pow (submoduleInProof_59 e).mapMatrix x j
theorem diagonalIdentity_19 (x : Fin e.s.N → e.W) : padicIntDistinct e (diagonal x) = diagonal fun i => submoduleInProof_59 e (x i) := diagonal_map (map_zero (submoduleInProof_59 e))
theorem powIdentity_354 {a b : Type} (x : Matrix a b e.W) (j : ℕ) : padicIntDistinct e ((p : e.W) ^ j • x) = (p : ℂ) ^ j • padicIntDistinct e x := Matrix.ext fun _ _ =>
  (map_mul (submoduleInProof_59 e) _ _).trans (by rw [map_pow, map_natCast]; rfl)
theorem subalgebraInProof_85 {b : Type} {E : Matrix _ b ℂ} {k : submoduleSystemCoprime e} (u : IsUnit k) : subalgebraInProof_9 e.w.V E (padicIntDistinct e k * E) := subalgebraInProof_71 (f := submoduleInProof_59 e) (fun _ => (e.ι _).2) u
theorem toW (h : ∀ i j, g i j ∈ subfieldInProof_4 e) (u : subalgebraInProof e.w.V g) : ∃ G : submoduleSystemCoprime e, padicIntDistinct e G = g ∧ G.map e.toRingHomSubtype = G :=
  ⟨of fun i j => ⟨⟨g i j, (h i j).1⟩, u i j⟩, rfl, Matrix.ext fun i j => Subtype.ext (Subtype.ext ((e.hK.1 _).trans (h i j).2))⟩
theorem polynomialConditionArithmetic {Γ Γ' : submoduleSystemCoprime e} (h : L.MvPolynomialIsHomogeneousCondition e.H.L g) (i : g * g' = 1) (s : g ∈ ChevalleyGroups.submoduleInProof_7 e.H ℂ (ChevalleyGroups.evalGt ⊤ e.μ)) (a : padicIntDistinct e Γ = (p : ℂ) ^ N • g)
    (b : padicIntDistinct e Γ' = (p : ℂ) ^ N • g') : mvPolynomialInProof_6 p e.H (ChevalleyGroups.evalGt ⊤ e.μ) N Γ := by
  refine ⟨fun x => injectiveInProof_11 ?_, ⟨Γ', injectiveInProof_11 ?_⟩, fun i j z => by_contra fun c => z (injectiveInProof_9 _ (Subtype.ext ?_))⟩
  · have k : ∀ x, padicIntDistinct e (ad e.H.L _ x) = _ := fun x => (algebraMapIdentity_2 (submoduleInProof_59 e) x).symm
    rw [powIdentity_354, mulIdentity_33, mulIdentity_33, k, k, ← ringHomMapMulVecEq, show Γ.map (submoduleInProof_59 e) = _ from a, a, smul_mulVec, L.matrixMapSmulEq, smul_mul_assoc, h,
      smul_mul_assoc, mul_smul_comm]
  · rw [mulIdentity_33, a, b, powIdentity_354, oneIdentity_28, smul_mul_smul_comm, i, ← pow_add, two_mul]
  · exact (congrFun₂ a i j).trans (by rw [Matrix.smul_apply, s i j c, smul_zero, map_zero]; rfl)
theorem le1Impl {u u'} {a b : Fin e.s.N → ℕ} (h : subalgebraInProof e.w.V ((p : ℂ) • g))
    (k : g * padicIntDistinct e (logBound_4 e.H u * diagonal fun i => (p : e.W) ^ a i) = padicIntDistinct e (logBound_4 e.H u' * diagonal fun i => (p : e.W) ^ b i)) (i) :
    a i ≤ b i + 1 := not_lt.1 fun l => by
  obtain ⟨r, q⟩ := Nat.exists_eq_add_of_lt l
  have := congrFun₂ k i i
  simp only [logBound_4, diagonal_mul_diagonal, diagonalIdentity_19, mul_diagonal, diagonal_apply_eq, map_mul, map_pow, map_natCast, q] at this
  have z := congrArg (submoduleInProof_59 e) (subMemSubmodule u' (e.H.wt i)).mul_inv
  rw [map_mul, map_one] at z
  refine isUnitIffEval e.w (mul_mem (mul_mem (h i i) (e.ι (subMemSubmodule u (e.H.wt i) * (subMemSubmodule u' (e.H.wt i))⁻¹.1)).2) (pow_mem (natCast_mem _ p) r))
    (mul_left_cancel₀ (valuationBound_7 (p := p) (b i)) ?_)
  change _ * (p * g i i * submoduleInProof_59 e _ * _ * _) = _
  rw [map_mul]
  linear_combination submoduleInProof_59 e (subMemSubmodule u' (e.H.wt i))⁻¹.1 * this + p ^ b i * z
theorem subalgebraDiagonalFMembership (w : IsRegularIsAdicCompleteCondition p e.W) (j0Impl : 0 < j) (i : g' * g = 1) {ν} (b : ∀ i, |e.H.wt i ⬝ᵥ ν| ≤ 1) (u)
    (h : subalgebraInProof e.w.V (g * padicIntDistinct e (logBound_4 e.H u * derivationSubmodule p e.H ν e.W) ^ j * g')) : subalgebraInProof e.w.V (g * diagonalFMembership ℂ e.H ν 1 * g') := by
  rw [← powIdentity_1068, logBound_4, derivationSubmodule, diagonal_mul_diagonal, diagonal_pow, diagonalIdentity_19] at h
  refine proj (u := h) i (fun _ => (e.ι _).2) _ fun i k a a' => ?_
  have := abs_le.1 (b k)
  obtain ⟨c, q⟩ := (isUnitInProof_2 w.2 ((subMemSubmodule u (e.H.wt i)).isUnit.pow j).neg (b := (subMemSubmodule u (e.H.wt k) * p ^ (1 - e.H.wt k ⬝ᵥ ν).toNat) ^ j -
    subMemSubmodule u (e.H.wt i) ^ j) (by
      rw [sub_neg_eq_add, sub_add_cancel]
      exact dvd_pow ((dvd_pow_self _ (by omega)).mul_left _) j0Impl.ne')).exists_left_inv
  exact ⟨submoduleInProof_59 e c, (e.ι c).2, by
    change _ * (submoduleInProof_59 e _ - submoduleInProof_59 e _) = 1
    rw [← map_sub, ← map_mul, ← map_one (submoduleInProof_59 e), ← q]; simp [a]⟩

variable (F S) in
def polynomialEqMatrix (α : FlipCondition D.n ℚ) : FlipCondition e.s.N ℂ := padicIntDistinct e F * idealEqFinrank α * padicIntDistinct e S
theorem subalgebraInProof_185 (h : DenEqvCondition D D d α) : subalgebraInProof e.w.V ((d : ℂ) • polynomialEqMatrix F S α) := by
  rw [polynomialEqMatrix, ← Matrix.smul_mul, ← Matrix.mul_smul]; exact ((subalgebraInProof_225 F).mul (subalgebraInProof_98 _ h)).mul (subalgebraInProof_225 S)
variable (hS : F * S = 1 ∧ ∀ d α, DenEqvCondition D D d α → Commute (idealEqFinrank α) (padicIntDistinct e (S * F)))
include hS
theorem finiteDimensionalAdjoin : padicIntDistinct e F * padicIntDistinct e S = 1 := by rw [← mulIdentity_33, hS.1, oneIdentity_28]
theorem gIdentity_38 (h : g * padicIntDistinct e F = g' * padicIntDistinct e F) : g = g' := by
  simpa only [Matrix.mul_assoc, finiteDimensionalAdjoin hS, mul_one] using congrArg (· * padicIntDistinct e S) h
theorem algebraMapEqRatFunc_2 (h : DenEqvCondition D D d α) : polynomialEqMatrix F S α * padicIntDistinct e F = padicIntDistinct e F * idealEqFinrank α := by
  rw [polynomialEqMatrix, Matrix.mul_assoc, Matrix.mul_assoc, ← mulIdentity_33, hS.2 d α h, mulIdentity_33, ← Matrix.mul_assoc, ← Matrix.mul_assoc, finiteDimensionalAdjoin hS, Matrix.one_mul]
theorem mulIdentity_1285 (h : DenEqvCondition D D d α) : polynomialEqMatrix F S α * polynomialEqMatrix F S β = polynomialEqMatrix F S (α * β) := by
  rw [polynomialEqMatrix.eq_1 F S β, ← Matrix.mul_assoc, ← Matrix.mul_assoc, algebraMapEqRatFunc_2 hS h, polynomialEqMatrix, castEqMatrix, Matrix.mul_assoc _ (idealEqFinrank α)]
theorem mulEqOne_109 (h : DenEqvCondition D D d α) : polynomialEqMatrix F S α * polynomialEqMatrix F S α⁻¹ = 1 := by rw [mulIdentity_1285 hS h, mulEqOne_3 h, polynomialEqMatrix, singleIdentity_4, Matrix.mul_one, finiteDimensionalAdjoin hS]
variable (f : Et e F)
include f
theorem gIdentityMapMatrix (h : DenEqvCondition D D d α) : L.MvPolynomialIsHomogeneousCondition e.H.L (polynomialEqMatrix F S α) := fun x => gIdentity_38 hS (by
  have k : ∀ z, idealEqFinrank α * ad D.L ℂ z = ad D.L ℂ (idealEqFinrank α *ᵥ z) * idealEqFinrank α := B.mapMatrixInProof (Rat.castHom ℂ) h.2.1.1
  have r := f.fr.1.2.1
  rw [← e.hH.2.1] at r
  rw [← one_mulVec x, ← finiteDimensionalAdjoin hS, ← mulVec_mulVec, mulVec_mulVec _ (polynomialEqMatrix F S α), Matrix.mul_assoc, ← r, ← Matrix.mul_assoc, Matrix.mul_assoc _ (polynomialEqMatrix F S α),
    algebraMapEqRatFunc_2 hS h, Matrix.mul_assoc, k, ← Matrix.mul_assoc, r, mulVec_mulVec _ (padicIntDistinct e F), Matrix.mul_assoc])
theorem subfieldMembership_12 (h : DenEqvCondition D D d α) (i j) : polynomialEqMatrix F S α i j ∈ subfieldInProof_4 e := by
  have a : (padicIntDistinct e F).map e.v.σ.toRingHom = padicIntDistinct e F := by
    conv_rhs => rw [← f.fr.2.1]
    exact Matrix.ext fun i j => (e.hK.1 (F i j).1).symm
  have b : (idealEqFinrank α).map e.v.σ.toRingHom = idealEqFinrank α := Matrix.ext fun _ _ => map_ratCast e.v.σ.toRingHom _
  refine ⟨show _ ∈ e.K from ?_, congrFun₂ (gIdentity_38 (g := (polynomialEqMatrix F S α).map e.v.σ.toRingHom) (g' := polynomialEqMatrix F S α) hS ?_) i j⟩
  · simp only [polynomialEqMatrix, Matrix.mul_apply]
    exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem (F i l).1.2 (SubfieldClass.ratCast_mem _ (α l k))) (S k j).1.2
  conv_lhs => rw [← a, ← Matrix.map_mul, algebraMapEqRatFunc_2 hS h, Matrix.map_mul, a, b, ← algebraMapEqRatFunc_2 hS h]
theorem matrixIdentity_10 : ∃ u, (logBound_4 e.H u).map e.toRingHomSubtype = logBound_4 e.H u ∧ (p : ℂ) • (padicIntDistinct e F * idealEqFinrank e.δ) = padicIntDistinct e (logBound_4 e.H u * derivationSubmodule p e.H e.μ e.W) * padicIntDistinct e F := by
  obtain ⟨-, ν, t, ⟨ht, st⟩, l, v⟩ := f.ty1 1 1 ⟨0, ⟨⟨0, botLtIdentity⟩, fun a _ => one_mulVec a, ⟨0, 0, by simp⟩, fun x i l n u v => by
    rw [L.valueEqZero, zero_mulVec, eq_comm, smul_eq_zero_iff_left n, Int.cast_eq_zero] at u
    rw [singleIdentity_4, one_mulVec] at v
    rw [u, ← smul_left_injective ℂ n ((one_smul ℂ x).trans v), map_one, zpow_zero]⟩, mulOneMatrix (pow_pos mvPolynomialIsHomogeneous.pos _), zero_mem _,
    fun x _ => by rw [L.valueEqZero, zero_mulVec]⟩
  obtain ⟨τ, t', ⟨ht', -⟩, ⟨-, -, k, -⟩, v'⟩ := f.ty2 1 (-ν) fun i => by rw [dotProduct_neg, abs_neg]; exact l i
  obtain ⟨u, -, rfl⟩ := ChevalleyGroups.Decompositions.coeffIff.1 ht
  obtain ⟨u', -, rfl⟩ := ChevalleyGroups.Decompositions.coeffIff.1 ht'
  rw [pow_one] at k
  rw [one_mul, mulIdentity_33] at v
  rw [castEqMatrix, ← Matrix.mul_assoc, ← algebraMapEqRatFunc_2 hS k, Matrix.mul_assoc, ← Matrix.mul_smul, v, ← Matrix.mul_assoc, mulIdentity_33 _ F] at v'
  have e1 := gIdentity_38 hS v'
  have e2 := congrArg (polynomialEqMatrix F S τ⁻¹ * ·) e1.symm
  simp only [← mul_assoc, mul_eq_one_comm.1 (mulEqOne_109 hS k), one_mul] at e2
  have : sumSubDistribSubEqAddNegGt p e.H e.μ 1 ν e.W = (p : e.W) ^ 1 • derivationSubmodule p e.H e.μ e.W := by
    rw [derivationSubmodule, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => (congrArg _ ?_).trans (pow_add _ _ _))
    have a := le1Impl (subalgebraInProof_185 k) e1 i
    have b := le1Impl (subalgebraInProof_185 (addIff k)) e2 i
    have := abs_le.1 (l i)
    have := abs_le.1 (singleEqAdd e.tosubmoduleInProof_7 i)
    simp only [dotProduct_add, dotProduct_neg, Nat.cast_one, one_smul] at a b ⊢
    omega
  rw [this, mul_smul_comm, powIdentity_354, Matrix.smul_mul, two_mul, pow_add, mul_smul, pow_one, pow_one] at v
  exact ⟨u, st, smul_right_injective _ (Nat.cast_ne_zero.2 mvPolynomialIsHomogeneous.ne_zero) v⟩
theorem subalgebraInProof_232 {d'} (h : DenEqvCondition D D d α) (h' : DenEqvCondition D D d' α') (o : DisjointRenamingCondition e.w D α) (o' : DisjointRenamingCondition e.w D α')
    (r : subalgebraInProof_9 e.w.V (padicIntDistinct e F * idealEqFinrank α) (padicIntDistinct e F * idealEqFinrank α')) : subalgebraInProof e.w.V (idealEqFinrank (α' * α⁻¹)) := by
  obtain ⟨k, -, u, -, -, r⟩ := r.mul (idealEqFinrank α⁻¹)
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← castEqMatrix, mulEqOne_7 h, Matrix.mul_one] at r
  rw [← mul_one (idealEqFinrank _), ← add_sub_cancel (padicIntDistinct e (S * F)) 1, mul_add, hS.2 _ _ (mulApplyOfRealAdd h' (addIff h))]
  refine .add ?_ fun a b => (mulVecMulVecSubmoduleSystem (addIff h) o' (submoduleToEquiv h o) (fun i => (1 - padicIntDistinct e (S * F)) i b) ((f.fr.1.2.2.1 _).1
    (funext fun i => ?_))).1 (fun i => submoduleEqElim.intermediateFieldGt (subalgebraInProof_225 _) i b) a
  · rw [mulIdentity_33, Matrix.mul_assoc, r]; exact (subalgebraInProof_225 S).mul (u.mul (subalgebraInProof_225 F))
  · change (padicIntDistinct e F * (1 - padicIntDistinct e (S * F) : FlipCondition D.n ℂ) : subringInProof_4 e) i b = 0
    rw [Matrix.mul_sub, mulIdentity_33, ← Matrix.mul_assoc, finiteDimensionalAdjoin hS, Matrix.one_mul, Matrix.mul_one, sub_self]; rfl
theorem inj {d'} (h3 : 3 < p) (h : DenEqvCondition D D d α) (h' : DenEqvCondition D D d' α') (o : DisjointRenamingCondition e.w D α) (o' : DisjointRenamingCondition e.w D α') (k : matrixInProof_10 p α ∈ existsSingle D p 3)
    (k' : matrixInProof_10 p α' ∈ existsSingle D p 3) (r : subalgebraInProof_9 e.w.V (padicIntDistinct e F * idealEqFinrank α) (padicIntDistinct e F * idealEqFinrank α')) : ∃ γ ∈ D.subMembership 3, α' = algebraMapIffMul γ * α := by
  have q : matrixInProof_10 p (α' * α⁻¹) ∈ existsSingle D p 3 := by rw [matrixIdentity_17, ← matrixIdentity_45 h]; exact mulMemExistsSingle k' (existsSingleMembership h3 k)
  obtain ⟨γ, m, z⟩ := ratLog (existsCoprime e.w (j := 0) (mulApplyOfRealAdd h' (addIff h)) q (by simpa using subalgebraInProof_232 hS f h h' o o' r) (by
    rw [inv_eq_right_inv (ChevalleyGroups.Decompositions.mulEqOne_6 (mulEqOne_3 h') (mulEqOne_2 h))]
    simpa using subalgebraInProof_232 hS f h' h o' o r.symm)) (by simp) three_pos (c3Impl h3) q
  exact ⟨γ, m, by rw [← z, mul_assoc, mulEqOne_2 h, mul_one]⟩
theorem detLog (w : IsRegularIsAdicCompleteCondition p e.W) (K : ∀ A A' : FlipCondition e.s.N (subfieldInProof_4 e), L.MvPolynomialIsHomogeneousCondition e.H.L A → A * A' = 1 →
      subalgebraInProof (e.w.V.comap (subfieldInProof_4 e).subtype) (A * diagonalFMembership _ e.H e.μ 1 * A') → subalgebraInProof (e.w.V.comap (subfieldInProof_4 e).subtype) (A * diagonalFMembership _ e.H (-e.μ) 1 * A') →
      ∃ m m', L.MvPolynomialIsHomogeneousCondition e.H.L m' ∧ m' * m = 1 ∧ m' ∈ ChevalleyGroups.submoduleInProof_7 e.H _ (ChevalleyGroups.evalGt ⊤ e.μ) ∧ subalgebraInProof (e.w.V.comap (subfieldInProof_4 e).subtype) (A * m) ∧
        subalgebraInProof (e.w.V.comap (subfieldInProof_4 e).subtype) (m' * A')) (h : DenEqvCondition D D d α) (h1 : DenEqvCondition D D (p ^ N) (α * (e.δ ^ N)⁻¹)) (j0Impl : 0 < j)
    (h2 : DenEqvCondition D D (p ^ j) (α * e.δ ^ j * α⁻¹)) : ∃ Γ, mvPolynomialInProof_6 p e.H (ChevalleyGroups.evalGt ⊤ e.μ) N Γ ∧ Γ.map e.toRingHomSubtype = Γ ∧
      subalgebraInProof_9 e.w.V (padicIntDistinct e (Γ * derivationSubmodule p e.H e.μ e.W ^ N) * padicIntDistinct e F) ((p : ℂ) ^ (2 * N) • (padicIntDistinct e F * idealEqFinrank α)) := by
  obtain ⟨u, injectiveIdentity, dl⟩ := matrixIdentity_10 hS f
  have finrankEqSubmodule : ∀ j, (p : ℂ) ^ j • (padicIntDistinct e F * idealEqFinrank (e.δ ^ j)) = padicIntDistinct e (logBound_4 e.H u * derivationSubmodule p e.H e.μ e.W) ^ j * padicIntDistinct e F := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_smul, pow_succ e.δ, castEqMatrix, ← Matrix.mul_assoc, ← Matrix.smul_mul, ih, Matrix.mul_assoc,
        ← Matrix.mul_smul, dl, pow_succ, Matrix.mul_assoc]
  have hDelIdentity := (coprimeOneLeftSucc f.del.1 f.del.2 N).1
  have matrixLog : padicIntDistinct e (logBound_4 e.H u⁻¹ * derivationSubmodule p e.H (-e.μ) e.W) ^ j * padicIntDistinct e (logBound_4 e.H u * derivationSubmodule p e.H e.μ e.W) ^ j = (p : ℂ) ^ (j + j) • 1 := by
    rw [← powIdentity_1068, ← powIdentity_1068, ← mulIdentity_33, ← oneIdentity_28, ← powIdentity_354, smul_one_eq_diagonal]
    simp only [logBound_4, derivationSubmodule, diagonal_mul_diagonal, diagonal_pow]
    refine congrArg (padicIntDistinct e ∘ diagonal) (funext fun i => ?_)
    have := abs_le.1 (singleEqAdd e.tosubmoduleInProof_7 i)
    rw [Pi.pow_apply, Pi.pow_apply, ← mul_pow, mul_mul_mul_comm, ← Units.val_mul, ← ChevalleyGroups.Decompositions.mulIdentity_225, inv_mul_cancel, ← pow_add, dotProduct_neg,
      show (1 - -(e.H.wt i ⬝ᵥ e.μ)).toNat + (1 - e.H.wt i ⬝ᵥ e.μ).toNat = 2 by omega, ← two_mul, pow_mul]
    simp [subMemSubmodule]
  obtain ⟨β, rfl⟩ : ∃ β, α = β * e.δ ^ N := ⟨_, by rw [mul_assoc α, mulEqOne_2 hDelIdentity, mul_one]⟩
  rw [mul_assoc, mulEqOne_3 hDelIdentity, mul_one] at h1
  have r := mulEqOne_109 hS h1
  have l := mul_eq_one_comm.1 r
  have y1Impl : polynomialEqMatrix F S β * padicIntDistinct e (logBound_4 e.H u * derivationSubmodule p e.H e.μ e.W) ^ j * polynomialEqMatrix F S β⁻¹ = (p : ℂ) ^ j • polynomialEqMatrix F S (β * e.δ ^ N * e.δ ^ j * (β * e.δ ^ N)⁻¹) := by
    rw [polynomialEqMatrix.eq_1 F S β⁻¹, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (padicIntDistinct e F), ← finrankEqSubmodule, Matrix.mul_smul, ← Matrix.mul_assoc,
      algebraMapEqRatFunc_2 hS h1, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_inv_rev, mul_assoc β, pow_mul_comm, ← mul_assoc, mul_assoc β, mul_assoc (e.δ ^ j),
      mulEqOne_3 hDelIdentity, mul_one, polynomialEqMatrix, castEqMatrix, castEqMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have y2 : polynomialEqMatrix F S β * padicIntDistinct e (logBound_4 e.H u⁻¹ * derivationSubmodule p e.H (-e.μ) e.W) ^ j * polynomialEqMatrix F S β⁻¹ = (p : ℂ) ^ j • polynomialEqMatrix F S (β * e.δ ^ N * e.δ ^ j * (β * e.δ ^ N)⁻¹)⁻¹ :=
    smul_right_injective _ (valuationBound_7 (p := p) j) (by
      dsimp only
      rw [← mul_one (_ * _ * _), ← mulEqOne_109 hS h2, ← mul_smul_comm, ← smul_mul_assoc, ← y1Impl, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (polynomialEqMatrix F S β),
        l, mul_one, mul_assoc (polynomialEqMatrix F S β), matrixLog, mul_smul_comm, mul_one, smul_mul_assoc, r, smul_mul_assoc, one_mul, pow_add, mul_smul])
  have i1Impl := subalgebraDiagonalFMembership w j0Impl l (singleEqAdd e.tosubmoduleInProof_7) u (y1Impl ▸ Nat.cast_pow (α := ℂ) p j ▸ subalgebraInProof_185 h2)
  have i2Impl := subalgebraDiagonalFMembership w j0Impl l (fun i => by rw [dotProduct_neg, abs_neg]; exact singleEqAdd e.tosubmoduleInProof_7 i) u⁻¹ (y2 ▸ Nat.cast_pow (α := ℂ) p j ▸ subalgebraInProof_185 (addIff h2))
  have a1 := Nat.cast_pow (α := ℂ) p N ▸ subalgebraInProof_185 (F := F) (S := S) h1
  have a2 := Nat.cast_pow (α := ℂ) p N ▸ subalgebraInProof_185 (F := F) (S := S) (addIff h1)
  have hm := gIdentityMapMatrix hS f h1
  rw [castEqMatrix, ← Matrix.mul_assoc, ← algebraMapEqRatFunc_2 hS h1, Matrix.mul_assoc, two_mul, pow_add, mul_smul, ← Matrix.mul_smul, finrankEqSubmodule]
  let s := (subfieldInProof_4 e).subtype.mapMatrix (m := Fin e.s.N)
  obtain ⟨A, a⟩ : ∃ A, s A = polynomialEqMatrix F S β := ⟨of fun i j => ⟨_, subfieldMembership_12 hS f h1 i j⟩, rfl⟩
  obtain ⟨A', a'⟩ : ∃ A, s A = polynomialEqMatrix F S β⁻¹ := ⟨of fun i j => ⟨_, subfieldMembership_12 hS f (addIff h1) i j⟩, rfl⟩
  have pm : ∀ ν, diagonalFMembership ℂ e.H ν 1 = s (diagonalFMembership _ e.H ν 1) := fun ν => ((diagonal_map (map_zero _)).trans (by simp [diagonalFMembership, apply_ite])).symm
  rw [← a] at r l i1Impl i2Impl a1 hm ⊢
  rw [← a'] at r l i1Impl i2Impl a2
  rw [pm, ← map_mul, ← map_mul] at i1Impl i2Impl
  obtain ⟨m, m', b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ := K A A' (aevalSubEqZero (subfieldInProof_4 e).subtype.injective hm)
    (Matrix.map_injective (subfieldInProof_4 e).subtype.injective (show s _ = s _ by rw [map_mul, r, map_one])) i1Impl i2Impl
  replace b2Impl : s m' * s m = 1 := by rw [← map_mul, b2Impl, map_one]
  replace b4Impl : subalgebraInProof e.w.V (s A * s m) := map_mul s A m ▸ b4Impl
  replace pointSubmoduleLePow : subalgebraInProof e.w.V (s m' * s A') := map_mul s m' A' ▸ pointSubmoduleLePow
  have fx : ∀ m i j, ((p : ℂ) ^ N • s m) i j ∈ subfieldInProof_4 e := fun m i j => mul_mem (pow_mem (natCast_mem _ p) N) (m i j).2
  obtain ⟨Γ, c1, c2⟩ := toW (fx m') (by have := pointSubmoduleLePow.mul a1; rwa [mul_smul_comm, mul_assoc, l, mul_one] at this)
  obtain ⟨Γ', c3Impl, -⟩ := toW (fx m) (by have := a2.mul b4Impl; rwa [smul_mul_assoc, ← mul_assoc, l, one_mul] at this)
  have evalEqSuccAbove : logBound_4 e.H u ^ N = logBound_4 e.H (u ^ N) := N.rec (by simp [ChevalleyGroups.Decompositions.oneIdentity_18]) fun N ih => by rw [pow_succ, pow_succ, ih, ChevalleyGroups.Decompositions.logBoundIdentity]
  refine ⟨Γ * logBound_4 e.H (u ^ N), polynomialConditionArithmetic (Γ' := logBound_4 e.H (u ^ N)⁻¹ * Γ') ((ChevalleyGroups.mapMatrixInProof_6 _ b1Impl).mul (ChevalleyGroups.mapMatrixInProof_6 (submoduleInProof_59 e) (ChevalleyGroups.Decompositions.logBound_51 (u ^ N))))
    (ChevalleyGroups.Decompositions.mulEqOne_6 b2Impl ((mulIdentity_33 _ _).symm.trans (by rw [ChevalleyGroups.Decompositions.logBoundEqOne, oneIdentity_28]))) (ChevalleyGroups.mulMemSubmodule (fun i j c => ?_) (fun i j c => ?_) (ChevalleyGroups.Decompositions.addMemMvPolynomialMem _))
    (by rw [mulIdentity_33, c1, smul_mul_assoc]; rfl) (by rw [mulIdentity_33, c3Impl, mul_smul_comm]), ?_, _, _, b4Impl, pointSubmoduleLePow, ?_, ?_⟩
  · exact (congrArg (subfieldInProof_4 e).subtype (b3Impl i j c)).trans (map_zero _)
  · exact (congrArg (submoduleInProof_59 e) (ChevalleyGroups.diagonalMemSubmodule (zero_mem _) _ i j c)).trans (map_zero _)
  · rw [Matrix.map_mul, c2, ← evalEqSuccAbove, Matrix.map_pow, injectiveIdentity]
  · exact ChevalleyGroups.Decompositions.mulEqOne_6 b2Impl l
  · rw [← evalEqSuccAbove, mul_assoc Γ, ← Commute.mul_pow (commute_diagonal _ _), mulIdentity_33 Γ, c1, powIdentity_1068, smul_mul_assoc, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc (s m'), ← Matrix.mul_assoc (_ * s m), mul_assoc, mul_eq_one_comm.1 b2Impl, mul_one]

end PureShimura.PadicEtaleCharts.subringInProof_3
