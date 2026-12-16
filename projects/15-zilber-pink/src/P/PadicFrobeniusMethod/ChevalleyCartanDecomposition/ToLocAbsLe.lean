import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.MulVecMulVecL
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.CompAssocG
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.Subring

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.SplitTorusWeights
open Matrix PureShimura.L PureShimura.ChevalleyGroups PureShimura.LT.A PadicFrobenius PadicFrobenius.K PadicFrobenius.A Complex
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Decompositions (subMemSubmodule logBound_4)
open matrixInProof_3 (idealEqFinrank algebraicIndependentEqZero DenEqvCondition DisjointRenamingCondition)
variable {p : ℕ}

def submoduleInProof_37 (e : Loc p) : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem injectiveSubmodule (e : Loc p) : Function.Injective (submoduleInProof_37 e) := Subtype.val_injective.comp (injectiveInProof_9 e)
theorem submoduleIdentity_142 (e : Loc p) (w) : submoduleInProof_37 e (e.toRingHomSubtype w) = e.v.σ (submoduleInProof_37 e w) := e.hK.1 w.1
theorem submoduleMembership_59 (e : Loc p) (w) : submoduleInProof_37 e w ∈ e.w.V := (e.ι w).2
theorem submoduleEqM (k : IsAlgebraicLocCondition) {ι a b : Type} [Finite ι] [Finite a] [Finite b] (R : ι → Matrix a b ℂ → Prop) (u : ∀ i M M', R i M → R i M' → M = M')
    (s : ∀ i M (σ : valuationSubringArithmeticAction), R i M → R i (M.map σ)) : ∃ c, ∀ p (e : Loc p), c < p → ∀ i M, R i M → ∃ M₀ : Matrix a b e.W, M₀.map (submoduleInProof_37 e) = M := by
  have : ∀ t : ι × a × b, ∃ c, ∀ M, R t.1 M → ∀ p (e : Loc p), c < p → ∃ w, submoduleInProof_37 e w = M t.2.1 t.2.2 := fun t => by
    by_cases! h : ∃ M, R t.1 M
    · obtain ⟨M, h⟩ := h
      obtain ⟨q, f⟩ := algebraMapIdentity_5 fun σ => congrFun₂ (u _ _ _ (s _ _ σ h) h) t.2.1 t.2.2
      exact (k.1 _ (f ▸ isAlgebraic_algebraMap q)).imp fun c g M' h' => u _ _ _ h h' ▸ g
    · exact ⟨0, fun M g => (h M g).elim⟩
  choose c h using this
  obtain ⟨c', g⟩ := Finite.exists_le c
  refine ⟨c', fun p e l i M r => ?_⟩
  choose w f using fun x y => h (i, x, y) M r p e ((g _).trans_lt l)
  exact ⟨of w, Matrix.ext f⟩
theorem unitsIdentity_2 {R R' : Type} [CommRing R] [CommRing R'] {l : ℕ} (φ : R →+* R') (u : Fin l → Rˣ) (w) :
    φ (subMemSubmodule u w) = (subMemSubmodule (fun k => Units.map (φ : R →* R') (u k)) w).1 := by
  change (Units.map (φ : R →* R') _).1 = _
  simp only [subMemSubmodule, map_prod, map_zpow]
theorem outMembership {R : Type} [CommRing R] {l : ℕ} {φ : R →+* R} {u : Fin l → Rˣ} (h : ∀ k, φ (u k) = u k) (w) : φ (subMemSubmodule u w) = subMemSubmodule u w := by
  rw [unitsIdentity_2, show (fun k => Units.map (φ : R →* R) (u k)) = u from funext fun k => Units.ext (h k)]
theorem logBoundIdentity_3 {R R' : Type} [CommRing R] [CommRing R'] {n l : ℕ} (H : SingleSubmoduleSpanCoprimeData n l) (φ : R →+* R') (u : Fin l → Rˣ) :
    (logBound_4 H u).map φ = logBound_4 H fun k => Units.map φ (u k) := by simp only [logBound_4, diagonal_map (map_zero φ), unitsIdentity_2]
theorem valuationBound_7 (e : Loc p) : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e.v.hp.1.ne_zero
theorem cardEqAlgebraMap (w : SubringCountableCondition) (e : Loc p) {c : ℂ} (m : c ∈ e.K) (z : c ≠ 0) (s : e.v.σ c = c) :
    ∃ (k : ℤ) (u : e.Wˣ), e.toRingHomSubtype u = u ∧ c = submoduleInProof_37 e u * p ^ (-k) := by
  have := (w.2 p e).1.1
  obtain ⟨-, pa, valuationBound, -⟩ := valuationSubringInProof_3 w e
  have k : ∀ a : e.W, submoduleInProof_37 e a ≠ 0 → ∃ (j : ℕ) (u : e.Wˣ), submoduleInProof_37 e a = submoduleInProof_37 e u * p ^ j := fun a h => by
    obtain ⟨j, b, f, rfl⟩ := WfDvdMonoid.max_power_factor' (a₀ := a) (x := p) (fun o => h (o ▸ map_zero _))
      fun o => valuationBound.ne_top (Ideal.span_singleton_eq_top.2 o)
    exact ⟨j, (isUnitInProof_3 pa valuationBound f).unit, by simp [mul_comm]⟩
  obtain ⟨j, u, f⟩ : ∃ (k : ℤ) (u : e.Wˣ), c = submoduleInProof_37 e u * p ^ (-k) := (e.W.mem_or_inv_mem ⟨c, m⟩).elim
    (fun h => let ⟨j, u, f⟩ := k ⟨_, h⟩ z; ⟨-j, u, f.trans (by simp)⟩) fun h => by
      obtain ⟨j, u, f⟩ := k ⟨_, h⟩ (inv_ne_zero z)
      exact ⟨j, u⁻¹, inv_injective (f.trans (by simp [mul_comm]))⟩
  refine ⟨j, u, injectiveSubmodule e (mul_right_cancel₀ (zpow_ne_zero (-j) (valuationBound_7 e)) ?_), f⟩
  rw [submoduleIdentity_142, ← f, ← s, f, map_mul, map_zpow₀, map_natCast]
theorem polynomialMvPolynomial_3 (e : Loc p) (u : e.Wˣ) (k : ℤ) : e.w.V.valuation (submoduleInProof_37 e u * p ^ k) = e.w.V.valuation p ^ k ∧ (submoduleInProof_37 e u * p ^ k ∈ e.w.V ↔ 0 ≤ k) := by
  have a : e.w.V.valuation (submoduleInProof_37 e u * p ^ k) = e.w.V.valuation p ^ k := by
    rw [map_mul, map_zpow₀, show e.w.V.valuation (submoduleInProof_37 e u) = 1 from (e.w.V.valuation_eq_one_iff _).1 (u.isUnit.map e.ι), one_mul]
  exact ⟨a, by rw [← e.w.V.valuation_le_one_iff, a, zpow_le_one_iff_right_of_lt_one₀ ((e.w.V.valuation.pos_iff).2 (valuationBound_7 e)) e.w.lt]⟩
theorem zeroLocusSubsetClosure (e : Loc p) {q : ℚ} {j : ℕ} (N : ℕ) (h : (((p ^ j : ℕ) : ℚ) * q).den = 1) (m : (p : ℂ) ^ N * q ∈ e.w.V) :
    (((p ^ N : ℕ) : ℚ) * q).den = 1 := by
  generalize f : ((p ^ N : ℕ) : ℚ) * q = r
  replace m : (r : ℂ) ∈ e.w.V := by simpa [← f] using m
  have p1 : (p : ℚ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero)
  have d : r.den ∣ p ^ j := Int.natCast_dvd_natCast.1 (by
    convert Rat.den_dvd (p ^ N * (((p ^ j : ℕ) : ℚ) * q).num) (p ^ j : ℕ)
    rw [Rat.divInt_eq_div, Int.cast_mul, Rat.coe_int_num_of_den_eq_one h, ← f]
    push_cast
    field_simp)
  refine Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right _ (e.v.hp.1.coprime_iff_not_dvd.2 fun ⟨c, g⟩ => ?_).symm) d
  obtain ⟨a, b, t⟩ := r.isCoprime_num_den
  refine absurd ((polynomialMvPolynomial_3 e 1 (-1)).2.1 ?_) (by norm_num)
  have t1 : (a * r.num + b * (p * c) : ℂ) = 1 := by rw [g] at t; exact_mod_cast t
  have t2 : (r * (p * c) : ℂ) = r.num := by have := r.mul_den_eq_num; rw [g] at this; exact_mod_cast this
  rw [Units.val_one, map_one, one_mul, _root_.zpow_neg_one, inv_eq_of_mul_eq_one_right (show (p : ℂ) * ((a * r + b) * c) = 1 by linear_combination t1 + a * t2)]
  exact mul_mem (add_mem (mul_mem (intCast_mem _ _) m) (intCast_mem _ _)) (natCast_mem _ _)

variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {τ : FlipCondition D.n ℚ} {ν : Fin e.l₀ → ℤ} {u : Fin e.l₀ → e.Wˣ} {h : MatrixMvPolynomialCondition D.n ℂ}
theorem normLeCard {T a b c : Type} [Fintype b] [SetLike T ℂ] [SubringClass T ℂ] {A : T} {M : Matrix a b ℂ} {M' : Matrix b c ℂ}
    (h : ∀ i j, M i j ∈ A) (h' : ∀ i j, M' i j ∈ A) (i j) : (M * M') i j ∈ A := sum_mem fun _ _ => mul_mem (h _ _) (h' _ _)
theorem aMembership_26 {T a b : Type} [Fintype b] [SetLike T ℂ] [SubringClass T ℂ] {A : T} {M : Matrix a b ℂ} {x : b → ℂ}
    (h : ∀ i j, M i j ∈ A) (h' : ∀ i, x i ∈ A) (i) : (M *ᵥ x) i ∈ A := sum_mem fun _ _ => mul_mem (h _ _) (h' _)
theorem matrixInProof_422 {d} (k : DenEqvCondition D D d τ) : matrixInProof_25 D.L D.L (idealEqFinrank τ) := matrixIff_3.2 (B.mapMatrixInProof (Rat.castHom ℂ) k.2.1.1)
variable (e) in
structure mvPolynomialInProof_2 : Prop where
  w : SubringCountableCondition
  d : AlgebraicNumbersMatrixIntermediate D e.𝔱 e.H₀ e.P₀
  P : ∃ P P' : FlipCondition D.n e.W, padicIntDistinct e P = e.P₀ ∧ padicIntDistinct e P' = e.P₀⁻¹
variable (e τ ν u) in
def matrixInProof_16 : Prop := (∀ k, e.toRingHomSubtype (u k) = u k) ∧
  idealEqFinrank τ * e.P₀ = e.P₀ * diagonal fun j => submoduleInProof_37 e.toLoc (subMemSubmodule u (e.H₀.wt j)) * (p : ℂ) ^ (-(e.H₀.wt j ⬝ᵥ ν))
theorem tendstoGtAtTop_2 {u : Fin e.l → e.Wˣ} (h : ∀ k, e.toRingHomSubtype (u k) = u k) : logBound_4 e.H u ∈ EvalMeasurableSetCondition e :=
  ⟨Decompositions.logBoundMemSubring u, (logBoundIdentity_3 _ _ _).trans (congrArg _ (funext fun k => Units.ext (h k)))⟩
theorem matrixInProof_16.fin {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {V ν' u' N} (w : arithmeticRoth e.H e.H₀ (padicIntDistinct e F * e.P₀) V) (i : IsUnit e.P₀) (g : matrixInProof_16 e τ ν u) (g' : matrixInProof_16 e e.δ ν' u') (m : V *ᵥ ν' = e.μ)
    (b : ∀ i, |e.H.wt i ⬝ᵥ V *ᵥ ν| ≤ (N : ℕ)) :
    ∃ t ∈ EvalMeasurableSetCondition e, (p : ℂ) ^ (2 * N) • (padicIntDistinct e F * idealEqFinrank (τ * e.δ ^ N)) = padicIntDistinct e (t * sumSubDistribSubEqAddNegGt p e.H e.μ N (V *ᵥ ν) e.W * F) := by
  refine ⟨_, tendstoGtAtTop_2 (u := fun k => subMemSubmodule (u * u' ^ N) (V k)) fun k => outMembership (fun k => by simp [g.1, g'.1]) _, ?_⟩
  have k : idealEqFinrank (e.δ ^ N) * e.P₀ = _ := (congrArg (· * _) (map_pow (Rat.castHom ℂ).mapMatrix _ _)).trans (SemiconjBy.pow_right g'.2.symm N).eq.symm
  rw [← Matrix.mul_one (_ • _), ← Matrix.mul_one (padicIntDistinct e (_ * F)), ← mul_nonsing_inv _ (isUnitDet i), ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  rw [castEqMatrix, Matrix.smul_mul, Matrix.mul_assoc, mul_assoc, k, ← mul_assoc, g.2, mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_smul, mulIdentity_33,
    Matrix.mul_assoc (padicIntDistinct e _) (padicIntDistinct e F), diagonal_pow, diagonal_mul_diagonal, ← diagonal_smul, logBound_4, sumSubDistribSubEqAddNegGt, diagonal_mul_diagonal,
    show ∀ d, padicIntDistinct e (diagonal d) = diagonal fun i => submoduleInProof_37 e.toLoc (d i) from fun d => diagonal_map (map_zero (submoduleInProof_37 e.toLoc))]
  refine mvPolynomialEqInr.2 fun i j a => ?_
  have b1Impl := abs_le.1 (b i)
  have b2Impl := abs_le.1 (singleEqAdd e.tosubmoduleInProof_7 i)
  have cp : ∀ v, subMemSubmodule (u' ^ N) v = subMemSubmodule u' v ^ N := fun v => (Finset.prod_congr rfl fun k _ => by
    rw [Pi.pow_apply, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]).trans (Finset.prod_pow _ _ _)
  rw [prodZpowProdCommGt, ← w i j a, Decompositions.mulIdentity_225, cp, map_mul, map_pow, map_natCast, ← zpow_natCast (p : ℂ) (Int.toNat _), Int.toNat_of_nonneg (by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; nlinarith [Int.natCast_nonneg N])]
  simp only [Pi.smul_apply, Pi.pow_apply, w.inlIdentity_2 a, m, smul_eq_mul, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, mul_pow,
    dotProduct_add, dotProduct_smul, sub_eq_add_neg, neg_add, zpow_add₀ (valuationBound_7 e.toLoc), ← zpow_natCast (p : ℂ), ← zpow_natCast ((p : ℂ) ^ (_ : ℤ)),
    ← _root_.zpow_mul]
  push_cast
  rw [neg_mul, mul_comm _ (N : ℤ)]
  ring_nf
namespace mvPolynomialInProof_2
variable (s : mvPolynomialInProof_2 e)
include s
theorem existsNeZeroInjective {T : Type} [SetLike T ℂ] {A : T} (a : ∀ w, submoduleInProof_37 e.toLoc w ∈ A) : (∀ i j, e.P₀ i j ∈ A) ∧ ∀ i j, e.P₀⁻¹ i j ∈ A :=
  let ⟨_, _, b, c⟩ := s.P; ⟨fun _ _ => b ▸ a _, fun _ _ => c ▸ a _⟩
theorem mvPolynomialPolynomial_3 : e.P₀.map e.v.σ = e.P₀ ∧ e.P₀⁻¹.map e.v.σ = e.P₀⁻¹ := by
  have a : e.P₀.map e.v.σ = e.P₀ := Matrix.ext e.fix.2.2
  exact ⟨a, (inv_eq_right_inv (by
    conv_lhs => lhs; rw [← a]
    rw [← Matrix.map_mul, s.d.r, Matrix.map_one _ (map_zero _) (map_one _)])).symm⟩
theorem ringHomEqSupport {d} (k : DenEqvCondition D D d τ) (f : ∀ a ∈ e.𝔱, τ *ᵥ a = a) : ∃ ν u, matrixInProof_16 e τ ν u := by
  obtain ⟨v, a⟩ := s.d.tor (matrixInProof_422 k) (mulEqOne_7 k) fun x m => M.integralBoundLeLinearMap (W := LinearMap.eqLocus (idealEqFinrank τ).mulVecLin LinearMap.id) (fun t b =>
    funext fun i => ((Rat.castHom ℂ).map_mulVec τ t i).symm.trans (congrArg _ (congrFun (f t b) i))) m
  have b : logBound_4 e.H₀ v = e.P₀⁻¹ * (idealEqFinrank τ * e.P₀) := by rw [a, ← mul_assoc, s.d.natDegreeEqQ, one_mul]
  have c := s.existsNeZeroInjective (A := e.K) fun w => w.1.2
  choose ν u f g using fun k => (s.d.σ.base.1 k).elim fun i o => by
    have t : (v k : ℂ) = logBound_4 e.H₀ v i i := by rw [logBound_4, diagonal_apply_eq, o, Decompositions.singleIdentity_13]
    exact cardEqAlgebraMap s.w e.toLoc (c := v k) (t ▸ b ▸ normLeCard c.2 (normLeCard (fun i j => SubfieldClass.ratCast_mem _ _) c.1) i i) (v k).ne_zero (by
      rw [t, ← map_apply (f := e.v.σ), b, Matrix.map_mul, Matrix.map_mul, s.mvPolynomialPolynomial_3.1, s.mvPolynomialPolynomial_3.2,
        show (idealEqFinrank τ).map e.v.σ = idealEqFinrank τ from Matrix.ext fun i j => map_ratCast e.v.σ (τ i j)])
  refine ⟨ν, u, f, a.trans (congrArg _ (congrArg diagonal (funext fun j => ?_)))⟩
  rw [show v = (fun k => Units.map (submoduleInProof_37 e.toLoc) (u k)) * fun k => Units.mk0 _ (valuationBound_7 e.toLoc) ^ (-ν) k from
    funext fun k => Units.ext (by simpa using g k), Decompositions.mulIdentity_225, Decompositions.powIdentity_27, unitsIdentity_2]
  simp
variable (g : matrixInProof_16 e τ ν u)
include g
theorem int (N : ℕ) : (∀ i j, (p : ℂ) ^ N * τ i j ∈ e.w.V) ↔ ∀ j, e.H₀.wt j ⬝ᵥ ν ≤ N := by
  have c := s.existsNeZeroInjective (submoduleMembership_59 e.toLoc)
  have k := congrArg ((p : ℂ) ^ N • ·) g.2
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul] at k
  have v : ∀ j, ((p : ℂ) ^ N • fun j => submoduleInProof_37 e.toLoc (subMemSubmodule u (e.H₀.wt j)) * (p : ℂ) ^ (-(e.H₀.wt j ⬝ᵥ ν))) j ∈ e.w.V ↔ e.H₀.wt j ⬝ᵥ ν ≤ N :=
    fun j => by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← zpow_natCast, ← zpow_add₀ (valuationBound_7 e.toLoc), (polynomialMvPolynomial_3 _ _ _).2, ← sub_eq_add_neg, sub_nonneg]
  simp only [← v]
  generalize ((p : ℂ) ^ N • fun j => submoduleInProof_37 e.toLoc (subMemSubmodule u (e.H₀.wt j)) * (p : ℂ) ^ (-(e.H₀.wt j ⬝ᵥ ν))) = d at k
  refine ⟨fun a j => ?_, fun a => show ∀ i j, ((p : ℂ) ^ N • idealEqFinrank τ) i j ∈ e.w.V from ?_⟩
  · rw [← diagonal_apply_eq d, ← one_mul (diagonal d), ← s.d.natDegreeEqQ, mul_assoc, ← k]
    exact normLeCard c.2 (normLeCard (M := (p : ℂ) ^ N • idealEqFinrank τ) a c.1) j j
  · rw [← mul_one (_ • _), ← s.d.r, ← mul_assoc, k]
    exact normLeCard (normLeCard c.1 fun i j => by rw [diagonal_apply]; split_ifs; exacts [a i, zero_mem _]) c.2
theorem fderivIdentity {d} (k : DenEqvCondition D D d τ) : matrixInProof_16 e τ⁻¹ (-ν) u⁻¹ := by
  refine ⟨fun j => congrArg (fun x : e.Wˣ => x⁻¹.1) (Units.ext (g.1 j) : Units.map (e.toRingHomSubtype : e.W →* e.W) (u j) = u j), ?_⟩
  rw [← one_mul (_ * diagonal _), ← mulEqOne_15 k, mul_assoc, ← mul_assoc (idealEqFinrank τ), g.2, mul_assoc, diagonal_mul_diagonal]
  refine congrArg _ ((mul_one _).symm.trans (congrArg _ (diagonal_one.symm.trans (congrArg _ (funext fun j => ?_)))))
  rw [mul_mul_mul_comm, ← map_mul, ← Units.val_mul, ← Decompositions.mulIdentity_225, mul_inv_cancel, ← zpow_add₀ (valuationBound_7 e.toLoc)]
  simp [subMemSubmodule]
theorem valuationLePow {N : ℕ} (k : DenEqvCondition D D (p ^ N) τ) (j) : |e.H₀.wt j ⬝ᵥ ν| ≤ N := by
  have a := (s.int g N).1 fun i j => by
    obtain ⟨A, f⟩ := (addIff_2.1 k).2.2.2.2.1
    rw [show (p : ℂ) ^ N * τ i j = A i j by exact_mod_cast (congrFun₂ f i j).symm]
    exact intCast_mem _ _
  obtain ⟨i, f⟩ := Decompositions.topInProof s.d.σ j
  exact abs_le'.2 ⟨a j, Decompositions.eqNegOfAddEqZeroRightNegDotProductEq f ν ▸ a i⟩
theorem existsDetNatAbs {N j : ℕ} (k : DenEqvCondition D D (p ^ j) τ) (b : ∀ j, |e.H₀.wt j ⬝ᵥ ν| ≤ N) : DenEqvCondition D D (p ^ N) τ :=
  let ⟨_, a1, a2, a3, a4Impl, ackBound_2⟩ := addIff_2.1 k
  addIff_2.2 ⟨pow_pos e.v.hp.1.pos _, a1, a2, a3, isIntegralIffPolynomial.1 fun i j => zeroLocusSubsetClosure e.toLoc N (isIntegralIffPolynomial.2 a4Impl i j) ((s.int g N).2 (fun j => (abs_le'.1 (b j)).1) i j),
    isIntegralIffPolynomial.1 fun i j => zeroLocusSubsetClosure e.toLoc N (isIntegralIffPolynomial.2 ackBound_2 i j) ((s.int (s.fderivIdentity g k) N).2 (fun j => dotProduct_neg _ ν ▸ (abs_le'.1 (b j)).2) i j)⟩
variable (t : matrixInProof_3.DimFinrankCondition e.w e.𝔱 3 h τ) (m : h ∈ integralBound e.𝔱)
include t m
theorem val {j} {k : ℤ} (a : coeffGt e.H₀ j (e.P₀⁻¹ *ᵥ h) = k) : e.H₀.wt j ⬝ᵥ ν = -k := by
  have := t.2.2.2 (e.P₀ *ᵥ evalIdentity j) k _ (fun z => evalIdentityNeZero_3 (by rw [← s.d.mvPolynomialInProof_3 (evalIdentity _), z, mulVec_zero]))
    (by rw [← s.d.zMod_7 h, ← fderivIdentityEvalEq, ← s.d.valGt, evalIdentityEqCoeffGt (s.d.caImpl m), mulVec_smul, a]) (by rw [mulVec_mulVec, g.2, ← mulVec_mulVec, Decompositions.diagonalEqSingle, mulVec_smul])
  rw [(polynomialMvPolynomial_3 _ _ _).1] at this
  exact neg_eq_iff_eq_neg.1 (zpow_right_injective₀ ((e.w.V.valuation.pos_iff).2 (valuationBound_7 e.toLoc)) e.w.lt.ne this)
theorem existsMvPolynomialAeval (z : ∀ x, (∀ y ∈ D.X, D.ofRealIdentity_2 y *ᵥ x = 0) → ad D.L ℂ h *ᵥ x = 0) : DisjointRenamingCondition e.w D τ := fun x a => by
  have c := s.existsNeZeroInjective (submoduleMembership_59 e.toLoc)
  have k : ∀ x, (∀ i, (e.P₀ *ᵥ x) i ∈ e.w.V) ↔ ∀ i, x i ∈ e.w.V := fun x => ⟨fun b => s.d.mvPolynomialInProof_3 x ▸ aMembership_26 c.2 b, aMembership_26 c.1⟩
  have o := congrArg (e.P₀⁻¹ *ᵥ ·) (z x a)
  simp only [← fderivIdentityEvalEq, s.d.valGt.fderivIdentity s.d.r _ _, mulVec_zero] at o
  rw [← s.d.zMod_7 x, mulVec_mulVec _ (idealEqFinrank τ), g.2, ← mulVec_mulVec _ e.P₀, k, k]
  refine forall_congr' fun j => ?_
  rw [mulVec_diagonal]
  rcases mul_eq_zero.1 ((coeffGtIdentity (s.d.caImpl m) _ j).symm.trans (congrFun o j)) with b | b
  · rw [s.val g t m (k := 0) (b.trans Int.cast_zero.symm), neg_neg, zpow_zero, mul_one]
    exact ⟨mul_mem (submoduleMembership_59 _ _), fun f => by
      have := mul_mem (submoduleMembership_59 _ (subMemSubmodule u (e.H₀.wt j))⁻¹.1) f
      rwa [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at this⟩
  · rw [b, mul_zero]
end mvPolynomialInProof_2
theorem sIdentity_78 {n N} {L : LieLattice n} (k : (isKillingDistinct L ℂ).det ≠ 0) {Q : Matrix (Fin N) (Fin n) ℂ} {S S' : Matrix (Fin n) (Fin N) ℂ} (a : Q * S = 1)
    (a' : Q * S' = 1) (c : subalgebraInProof_5 L (S * Q)) (c' : subalgebraInProof_5 L (S' * Q)) : S = S' := by
  have := subalgebraInProof_5.aevalIff k (fun y => (c y).sub_left (c' y)) (by
    simp only [mul_sub, sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, a, a', Matrix.one_mul, sub_self])
  rw [← Matrix.mul_one S, ← a', ← Matrix.mul_assoc, sub_eq_zero.1 this, Matrix.mul_assoc, a', Matrix.mul_one]
theorem injectiveInProof_11 {a b : Type} : Function.Injective (padicIntDistinct e (a := a) (b := b)) := Matrix.map_injective (injectiveSubmodule e.toLoc)
theorem mvPolynomialInProof_2.evalGtIdentity (s : mvPolynomialInProof_2 e) {E V} (f : frameInProof e.tosubmoduleInProof_7 D.y₀ E) (q : MatrixStdSurjectiveProjectionData e.H e.H₀ (E * e.P₀)) (w : arithmeticRoth e.H e.H₀ (E * e.P₀) V) :
    (DenEqvCondition D D p e.δ ∧ DisjointRenamingCondition e.w D e.δ) ∧ ∃ ν u, matrixInProof_16 e e.δ ν u ∧ V *ᵥ ν = e.μ := by
  have t := e.oneLtLog.mulEqPow_2
  obtain ⟨j, k⟩ := t.1
  obtain ⟨ν, u, g⟩ := s.ringHomEqSupport k t.2.1
  have m := s.d.y0Impl I
  refine ⟨⟨(congrArg (DenEqvCondition D D · e.δ) (pow_one p)).mp (s.existsDetNatAbs g k fun j => ?_), s.existsMvPolynomialAeval g t m fun x a => ?_⟩, ν, u, g, baseSubmoduleEq e.hH.1 fun i => ?_⟩
  · obtain ⟨z, a, b⟩ := LT.mulEqDiagonal_2 D.mem (x := e.P₀ *ᵥ evalIdentity j) (fun z => evalIdentityNeZero_3 (by rw [← s.d.mvPolynomialInProof_3 (evalIdentity _), z, mulVec_zero])) (by
      rw [← s.d.zMod_7 (comapIdentity _), ← fderivIdentityEvalEq, ← s.d.valGt, evalIdentityEqCoeffGt (s.d.caImpl (M.comapIdentityMemIntegralBound e.factorialBound.1.2.2)), mulVec_smul])
    rwa [s.val g t m (k := -z) (by rw [mulVec_smul, map_smul, b, smul_eq_mul, ← mul_assoc]; simp), neg_neg]
  · rw [matrixMapSmulEq, smul_mulVec]
    exact (congrArg _ (a _ e.factorialBound.1.1)).trans (smul_zero _)
  · obtain ⟨j, a⟩ := q.row i
    rw [← w.inlIdentity_2 a, s.val g t m (k := -(e.H.wt i ⬝ᵥ e.μ)) (by
      rw [q.existsNeZeroInjective (s.d.caImpl m) a, ← mulVec_mulVec, s.d.zMod_7, Int.cast_neg, ← (f.co (s.d.zModMulVecMulVecMem q (s.d.y0Impl _))).2, neg_smul, mulVec_neg, map_neg, neg_neg]), neg_neg]

theorem etaleLam (w : SubringCountableCondition) (k : IsAlgebraicLocCondition) (ap : SubmoduleCardCondition_2) : ElimInrBindCondition := fun D C g selImpl => by
  choose b hb using g.hH.1.base.1
  have u1 : ∀ (t : Fin g.l → _) Q Q', (MatrixStdSurjectiveProjectionData g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → (MatrixStdSurjectiveProjectionData g.H g.H₀ Q' ∧ ∀ j, Q' (b j) (t j) = 1) → Q = Q' :=
    fun t Q Q' a a' => a.1.toPIdentity a'.1 hb a.2 a'.2
  have primrecGtUnpair : ∀ (t : Fin g.l → _) Q (σ : valuationSubringArithmeticAction), (MatrixStdSurjectiveProjectionData g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → MatrixStdSurjectiveProjectionData g.H g.H₀ (Q.map σ) ∧ ∀ j, Q.map σ (b j) (t j) = 1 :=
    fun t Q σ a => ⟨a.1.map σ, fun j => (congrArg σ (a.2 j)).trans (map_one σ)⟩
  obtain ⟨c₁, h₁⟩ := submoduleEqM k _ u1 primrecGtUnpair
  obtain ⟨c₂, h₂⟩ := submoduleEqM k (fun (t : Fin g.l → _) (S : Matrix (Fin D.n) (Fin g.s.N) ℂ) =>
      ∃ Q, (MatrixStdSurjectiveProjectionData g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) ∧ Q * S = 1 ∧ subalgebraInProof_5 g.H₀.L (S * Q))
    (fun t S S' ⟨Q, a, c, d⟩ ⟨Q', a', c', d'⟩ => by obtain rfl := u1 t Q Q' a a'; exact sIdentity_78 (detBound a.1.σ₀) c c' d d')
    fun t S σ ⟨Q, a, c, d⟩ => ⟨_, primrecGtUnpair t Q σ a, by rw [← Matrix.map_mul, c, Matrix.map_one _ (map_zero _) (map_one _)],
      by rw [← Matrix.map_mul]; exact d.map σ⟩
  obtain ⟨c₃, -, h₃⟩ := ap D C g selImpl
  refine ⟨c₁ + c₂ + c₃ + 1, by omega, fun p _ e u l => ?_⟩
  have s : mvPolynomialInProof_2 e := ⟨w, mulNonsingInvIsUnitIffIsUnitDet D C e.tosubgroupInProof_12, (h₃ p e u (by omega)).1⟩
  subst u
  obtain ⟨-, -, -, -, ⟨i, ci, -⟩, -⟩ := e.oneLtLog.idealIdentity_2
  obtain ⟨a, ha, x, E, on⟩ := e.matrixInProof_50.cover 1 D.y₀ (Nat.coprime_one_left p) ⟨i, ci⟩
  obtain ⟨g, g1, f, q, t, ht⟩ := s.d.existsNumberFieldFinrank onePosMvPolynomial_2 ((matrixIffFrame (s := e.tosubmoduleInProof_7)).1 (a.fr x _ E on).2.1) hb
  obtain ⟨Q, hQ⟩ := h₁ p e.toLoc (by omega) t _ ⟨q, ht⟩
  obtain ⟨S', e1, cd⟩ := q.freeAlgebraLePow
  obtain ⟨S, rfl⟩ := h₂ p e.toLoc (by omega) t S' ⟨_, ⟨q, ht⟩, e1, cd⟩
  obtain ⟨P, P', p1, p2⟩ := s.P
  have hF : padicIntDistinct e (Q * P') = g * E := by rw [mulIdentity_33, p2, show padicIntDistinct e Q = _ from hQ, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
  have sF := u1 t _ _ (primrecGtUnpair t _ e.v.σ ⟨q, ht⟩) ⟨q, ht⟩
  obtain ⟨g', g2, e2⟩ := Decompositions.mulEqOne (mvPolynomialInProof_10 e.hH.1).1.toTwoFamGenSymData g1
  have hE : E = g' * padicIntDistinct e (Q * P') := by rw [hF, ← Matrix.mul_assoc, mul_eq_one_comm.1 e2, Matrix.one_mul]
  rw [← hF] at f q e1 cd sF
  refine ⟨Q * P', ?_⟩
  clear hF hQ ht h₁ h₂ h₃ u1 primrecGtUnpair
  generalize Q * P' = F at *
  obtain ⟨V, sigmaInProof⟩ := q.sigmaInProof
  obtain ⟨dl, ν', u', kLeFinrank, mu⟩ := s.evalGtIdentity f q sigmaInProof
  refine ⟨⟨matrixIffFrame.2 f, injectiveInProof_11 ?_, fun a m => s.d.zModMulVecMulVecMem q (M.comapIdentityMemIntegralBound (submoduleMembership m))⟩, ⟨P * S, injectiveInProof_11 ?_, fun d α hk => ?_⟩, fun L a' m x y E' o => ?_, dl,
    fun N τ ⟨h, t, hk, m, z⟩ => ?_, fun N ν valuationLePow => ?_⟩
  · rw [Matrix.map_mul, s.mvPolynomialPolynomial_3.1] at sF
    rw [← Matrix.mul_one (padicIntDistinct e F), ← s.d.r, ← Matrix.mul_assoc, ← sF, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
    exact Matrix.ext fun i j => submoduleIdentity_142 _ _
  · rw [mulIdentity_33, mulIdentity_33, p1, ← Matrix.mul_assoc]
    exact e1.trans (Matrix.map_one _ (map_zero (submoduleInProof_37 e.toLoc)) (map_one (submoduleInProof_37 e.toLoc))).symm
  · have c := cd.cjImpl s.d.valGt s.d.r
    rw [mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, s.d.r, Matrix.mul_one, ← Matrix.mul_assoc] at c
    rw [mulIdentity_33, mulIdentity_33, p1]
    rw [Matrix.mul_assoc] at e1
    change Commute _ (e.P₀ * S.map (submoduleInProof_37 e.toLoc) * padicIntDistinct e F)
    generalize e.P₀ * S.map (submoduleInProof_37 e.toLoc) = T at *
    have k : ∀ d β, DenEqvCondition D D d β → T * padicIntDistinct e F * idealEqFinrank β * (T * padicIntDistinct e F) = T * padicIntDistinct e F * idealEqFinrank β := fun d β hk => ext_iff_mulVec.2 fun x => by
      have := (f.ker _).2 (valueEqZero_259 hk ((f.ker ((T * padicIntDistinct e F) *ᵥ x - x)).1 (by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, e1, Matrix.one_mul, sub_self])))
      rw [mulVec_sub, mulVec_sub, sub_eq_zero] at this
      simp only [← mulVec_mulVec] at this ⊢
      rw [this]
    have k1Impl := k _ _ (mulOneMatrix one_pos)
    have k2Impl := k _ _ hk
    have k3 := k _ _ (addIff hk)
    rw [singleIdentity_4, mul_one] at k1Impl
    generalize T * padicIntDistinct e F = π at *
    have := subalgebraInProof_5.aevalIff (detNeZero D.mem) (fun y => (c.cjImpl (matrixInProof_422 hk) (mulEqOne_7 hk) y).sub_left (c y)) (by
      linear_combination (norm := noncomm_ring) idealEqFinrank α * π * mulEqOne_15 hk * π * idealEqFinrank α⁻¹ + idealEqFinrank α * k1Impl * idealEqFinrank α⁻¹ - idealEqFinrank α * k3 - k2Impl * idealEqFinrank α⁻¹ - π * mulEqOne_7 hk + k1Impl)
    change idealEqFinrank α * π = π * idealEqFinrank α
    linear_combination (norm := noncomm_ring) this * idealEqFinrank α - idealEqFinrank α * π * mulEqOne_15 hk
  · obtain ⟨g₂, prodEqMul, rfl⟩ := e.matrixInProof_50.withLpEqStar _ _ a ha a' m _ _ _ _ _ _ on o
    exact ⟨_, mul_mem prodEqMul g2, by rw [Matrix.mul_assoc, ← hE]⟩
  · obtain ⟨ν, u, dg⟩ := s.ringHomEqSupport hk t.2.1
    have valuationLePow : ∀ i, |e.H.wt i ⬝ᵥ V *ᵥ ν| ≤ N := fun i => let ⟨j, a⟩ := q.row i; sigmaInProof.inlIdentity_2 a ν ▸ s.valuationLePow dg hk j
    obtain ⟨t', t1, t2⟩ := dg.fin sigmaInProof s.d.un kLeFinrank mu valuationLePow
    exact ⟨s.existsMvPolynomialAeval dg t (M.submoduleEqIntegralBound ▸ m) z, _, t', t1, valuationLePow, t2⟩
  · obtain ⟨measureInProof_22, rfl, z, y, co, z'⟩ := q.lift sigmaInProof ν
    have m := (s.d.aevalIff_3 _).2 (neg_mem co.1)
    obtain ⟨τ, t⟩ := e.oneLtLog.mvPolynomialEqLam _ (M.submoduleEqIntegralBound ▸ m) fun x l o a => by
      obtain ⟨j, r⟩ := Function.ne_iff.1 (show e.P₀⁻¹ *ᵥ x ≠ 0 from fun r => o (by rw [← s.d.zMod_7 x, r, mulVec_zero]))
      have := congrFun (congrArg (e.P₀⁻¹ *ᵥ ·) a) j
      simp only [← fderivIdentityEvalEq, s.d.valGt.fderivIdentity s.d.r _ _, s.d.mvPolynomialInProof_3, coeffGtIdentity (neg_mem co.1), mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
      exact ⟨_, by rw [← mul_right_cancel₀ r this, map_neg, co.2, ← Int.cast_neg]⟩
    obtain ⟨j, hk⟩ := t.1
    obtain ⟨ν, u, dg⟩ := s.ringHomEqSupport hk t.2.1
    obtain rfl : ν = measureInProof_22 := baseSubmoduleEq s.d.σ fun j => (s.val dg t m (by rw [s.d.mvPolynomialInProof_3, map_neg, co.2, ← Int.cast_neg])).trans (neg_neg _)
    obtain ⟨t', t1, t2⟩ := dg.fin sigmaInProof s.d.un kLeFinrank mu valuationLePow
    refine ⟨τ, t', t1, ⟨_, t, s.existsDetNatAbs dg hk fun j => ?_, M.submoduleEqIntegralBound ▸ m, fun x a => ?_⟩, t2⟩
    · by_cases! o : ∃ i, (padicIntDistinct e F * e.P₀) i j ≠ 0
      · exact o.elim fun i a => sigmaInProof.inlIdentity_2 a ν ▸ valuationLePow i
      · rw [z j (funext fun i => by simpa using o i)]; simp
    · rw [← s.d.zMod_7 x, ← fderivIdentityEvalEq, ← s.d.valGt, map_neg, LinearMap.neg_apply, z' _ (by rw [← mulVec_mulVec, s.d.zMod_7, (f.ker x).2 a]), neg_zero, mulVec_zero]

end PureShimura.PadicEtaleCharts.SplitTorusWeights
