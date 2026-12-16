import P.MixedShimuraVarieties.MixedShimuraData.RelativeInequalityAt
import P.MixedShimuraVarieties.MixedShimuraData.SumMulVecDotProductNeg

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.SiegelModel
open Matrix PureShimura PureShimura.L MixedShimura.S
open SiegelModularVarieties (matrixSymplecticGroup SubringIsHomogeneousOneData)
open OptimalSubvarieties (analyticAtIdentity bkImpl low SubringSubalgebraCondition subringInProof_9 subalgebraInProof_3)
variable {n g r : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {D : Datum n} {ρ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ} {K K' : Type} [Field K] [CharZero K] [Field K']
  [CharZero K'] {c c' : K} {a a' : matrixSymplecticGroup g K} {v v' : subringInProof_9 g r K} {S S' : subalgebraInProof_3 r K} {x y : MatrixMvPolynomialCondition n K}

theorem submoduleIdentity_23 (x : MatrixMvPolynomialCondition n K) : finrankLeMinpoly ρ K x = ∑ i, x i • mvPolynomialInProof_5 K (ρ (Pi.single i 1)) := rfl
theorem convRhsPiEqSumUnivEq_3 (x : MatrixMvPolynomialCondition n ℚ) : finrankLeMinpoly ρ ℚ x = ρ x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  exact (submoduleIdentity_23 x).trans (Finset.sum_congr rfl fun i _ => (ρ.map_smul _ _).symm)
theorem submoduleIdentityMapSumEq (φ : K →ₗ[ℚ] ℚ) (x : MatrixMvPolynomialCondition n K) : (finrankLeMinpoly ρ K x).map φ = ρ (φ ∘ x) := by
  rw [← convRhsPiEqSumUnivEq_3, submoduleIdentity_23, submoduleIdentity_23]
  exact (map_sum φ.mapMatrix _ _).trans (Finset.sum_congr rfl fun _ _ => mvPolynomialIdentity_39 φ _ _)
theorem finrankIdentity_11 (f : K →+* K') (x : MatrixMvPolynomialCondition n K) : (finrankLeMinpoly ρ K x).map f = finrankLeMinpoly ρ K' (f ∘ x) := by ext; simp [submoduleIdentity_23, mvPolynomialInProof_5, Matrix.sum_apply]
theorem castIdentity_11 (x : MatrixMvPolynomialCondition n ℚ) : finrankLeMinpoly ρ K (ofRealIdentity_3 K x) = mvPolynomialInProof_5 K (ρ x) := (finrankIdentity_11 (Rat.castHom K) x).symm.trans (by rw [convRhsPiEqSumUnivEq_3]; rfl)
theorem iffMatrixMapAdd {G : ℕ} {A : matrixSymplecticGroup G K} : SubringIsHomogeneousOneData A ↔ ∀ φ : K →ₗ[ℚ] ℚ, SubringIsHomogeneousOneData (A.map φ) := by
  have e : ∀ φ : K →ₗ[ℚ] ℚ, (Aᵀ * J (Fin G) K + J (Fin G) K * A).map φ = (A.map φ)ᵀ * J (Fin G) ℚ + J (Fin G) ℚ * A.map φ := fun φ => by
    rw [Matrix.map_add _ φ.map_add, show J (Fin G) K = mvPolynomialInProof_5 K (J (Fin G) ℚ) from (castInProof_5 (Rat.castHom K)).symm, algebraMapEqMul_2, algebraMapEqMul_3]; rfl
  exact ⟨fun h φ => (e φ).symm.trans (by rw [h, Matrix.map_zero _ φ.map_zero]),
    fun h => mEqN fun φ => (e φ).trans ((h φ).trans (Matrix.map_zero _ φ.map_zero).symm)⟩
theorem spanIdentity_13 {G : ℕ} : SubringIsHomogeneousOneData (0 : matrixSymplecticGroup G K) := by simp [SubringIsHomogeneousOneData]
theorem inrIdentity_20 (i j) : analyticAtIdentity c a v S (OptimalSubvarieties.e3Impl g r (.inr (.inl i))) (OptimalSubvarieties.e3Impl g r (.inr (.inr j))) = S i j := by simp [analyticAtIdentity, OptimalSubvarieties.detEqFromCols]
variable (M : SubringSubalgebraCondition)
include M
theorem bIdentity_2 : analyticAtIdentity c a v S = analyticAtIdentity c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' := ((M g r).1 K _ _ 0 _ _ _ _ _ _).2.1
theorem coeffMembershipEqA : OptimalSubvarieties.coeffMembership (analyticAtIdentity c a v S) = a := ((M g r).1 K c c 0 a a v v S S).2.2.1
theorem addIdentity_33 : analyticAtIdentity c a v S + analyticAtIdentity c' a' v' S' = analyticAtIdentity (c + c') (a + a') (v + v') (S + S') := by
  simpa using ((M g r).1 K c c' 1 a a' v v' S S').1
theorem subringEqZero : analyticAtIdentity (0 : K) (0 : matrixSymplecticGroup g K) (0 : subringInProof_9 g r K) 0 = 0 := by simpa using addIdentity_33 (c := (0 : K)) (c' := 0) (a := (0 : matrixSymplecticGroup g K)) (a' := 0) (v := (0 : subringInProof_9 g r K)) (v' := 0) (S := 0) (S' := 0) M
theorem mulIdentity_42 (t : K) : t • analyticAtIdentity c a v S = analyticAtIdentity (t * c) (t • a) (t • v) (t • S) := by
  simpa [subringEqZero M] using ((M g r).1 K 0 c t 0 a 0 v 0 S).1
theorem mulIdentityInjectiveEq : -analyticAtIdentity c a v S = analyticAtIdentity (-c) (-a) (-v) (-S) := by simpa using mulIdentity_42 (c := c) (a := a) (v := v) (S := S) M (-1)
namespace PbImpl
variable (P : PbImpl 𝔲 D ρ)
include P
omit M in
theorem injectiveInProof_85 : Function.Injective (finrankLeMinpoly ρ K) := (injective_iff_map_eq_zero _).2 fun x h => xEqZero_5 fun φ =>
  P.inj (by rw [← submoduleIdentityMapSumEq, h, Matrix.map_zero _ φ.map_zero, map_zero])
theorem ex (x : MatrixMvPolynomialCondition n K) : ∃ c a v S, SubringIsHomogeneousOneData a ∧ S.IsSymm ∧ finrankLeMinpoly ρ K x = analyticAtIdentity c a v S := by
  choose t ht using fun i => ((P.mulMemLinearMap _).2 ⟨Pi.single i 1, rfl⟩).2
  refine ⟨-∑ i, x i * t i, ((M g r).2.1 K _ _).1 ⟨iffMatrixMapAdd.2 fun φ => submoduleIdentityMapSumEq φ x ▸ ((P.mulMemLinearMap _).2 ⟨_, rfl⟩).1, fun j => ?_⟩⟩
  have : ∀ i, mvPolynomialInProof_5 K (ρ (Pi.single i 1)) *ᵥ low K g j = (t i : K) • low K g j := fun i => funext fun p => by
    have := congrArg (Rat.cast : ℚ → K) (congrFun (ht i j) p)
    by_cases e : p = .inl (Fin.natAdd g j) <;> simpa [low, mvPolynomialInProof_5, e, -Rat.cast_inj] using this
  rw [submoduleIdentity_23, sum_mulVec, neg_neg, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_mulVec, this, smul_smul]
theorem gEqInl (c : K) (h : SubringIsHomogeneousOneData a) (v : subringInProof_9 g r K) (h' : S.IsSymm) : ∃ x, finrankLeMinpoly ρ K x = analyticAtIdentity c a v S := by
  obtain ⟨p, q⟩ := ((M g r).2.1 K _ c).2 ⟨a, v, S, h, h', rfl⟩
  generalize analyticAtIdentity c a v S = A at p q
  obtain ⟨Λ, l⟩ := ρ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 P.inj)
  refine ⟨∑ i, ∑ j, A i j • ofRealIdentity_3 K (Λ (single i j 1)), mEqN fun φ => ?_⟩
  obtain ⟨x, e⟩ := (P.mulMemLinearMap (A.map φ)).1 ⟨iffMatrixMapAdd.1 p φ, φ (-c), fun j => funext fun i => by
    have := congrArg φ (congrFun (q j) i)
    by_cases e : i = .inl (Fin.natAdd g j) <;> simpa [low, e] using this⟩
  rw [submoduleIdentityMapSumEq, ← e, ← show Λ (ρ x) = x from LinearMap.congr_fun l x, e, matrix_eq_sum_single (A.map φ)]
  refine congrArg ρ (funext fun k => ?_)
  simp only [map_sum, Function.comp, Finset.sum_apply, Pi.smul_apply, ofRealIdentity_3, smul_eq_mul, map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← Rat.smul_def, map_smul, ← mul_one (φ _), ← smul_eq_mul (φ _), ← smul_single, map_smul]; simp [mul_comm]
omit M in
theorem mulIdentity_480 (x y : MatrixMvPolynomialCondition n K) : finrankLeMinpoly ρ K (ad D.L K x *ᵥ y) = finrankLeMinpoly ρ K x * finrankLeMinpoly ρ K y - finrankLeMinpoly ρ K y * finrankLeMinpoly ρ K x := by
  have : ∀ u, finrankLeMinpoly ρ K (ad D.L K (ofRealIdentity_3 K u) *ᵥ y) = finrankLeMinpoly ρ K (ofRealIdentity_3 K u) * finrankLeMinpoly ρ K y - finrankLeMinpoly ρ K y * finrankLeMinpoly ρ K (ofRealIdentity_3 K u) := fun u =>
    mEqN fun φ => by
      rw [submoduleIdentityMapSumEq, Matrix.map_sub _ φ.map_sub, castIdentity_11, algebraMapEqMul_2, algebraMapEqMul_3, submoduleIdentityMapSumEq, ← P.colIdentity, ← castHomIdentity_2]
      exact congrArg (fun A => ρ (φ ∘ (A *ᵥ y))) (algebraMapIdentity_2 (Rat.castHom K) u).symm
  rw [show x = ∑ i, x i • ofRealIdentity_3 K (Pi.single i 1) from funext fun j => by simp [ofRealIdentity_3, Pi.single_apply, apply_ite (Rat.cast : ℚ → K)]]
  simp only [sumIdentity_2, matrixMapSmulEq, sum_mulVec, smul_mulVec, map_sum, map_smul, this, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
theorem aevalIdentity_2 (e : finrankLeMinpoly ρ K x = analyticAtIdentity c a v S) : SubringIsHomogeneousOneData a ∧ S.IsSymm := by
  obtain ⟨_, _, _, _, p, q, e'⟩ := P.ex M x
  obtain ⟨-, rfl, -, rfl⟩ := (bIdentity_2 M).1 (e.symm.trans e')
  exact ⟨p, q⟩
theorem addIdentity_301 (e : finrankLeMinpoly ρ K x = analyticAtIdentity c a v S) (e' : finrankLeMinpoly ρ K y = analyticAtIdentity c' a' v' S') : finrankLeMinpoly ρ K (ad D.L K x *ᵥ y) =
    analyticAtIdentity 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (bkImpl v v' + (2 * c') • S - (2 * c) • S') := by
  rw [P.mulIdentity_480, e, e', ((M g r).1 K _ _ 0 _ _ _ _ _ _).2.2.2.2 (P.aevalIdentity_2 M e).1 (P.aevalIdentity_2 M e').1]
theorem castHomEqIffEq : finrankLeMinpoly ρ K (ofRealIdentity_3 K D.w) = analyticAtIdentity (-1) 0 0 0 := by
  rw [castIdentity_11, P.w, OptimalSubvarieties.submatrixIdentity_2, mulIdentityInjectiveEq M]
  exact (mulIdentitySurjectiveEq (Rat.castHom K) _ _ _ _).trans (by simp)
theorem zModIff {k : ℕ} (e : finrankLeMinpoly ρ K x = analyticAtIdentity c a v S) :
    x ∈ G D K k ↔ (r = 0 ∨ 0 = k * c) ∧ 0 = (k : K) • a ∧ v = (k : K) • v ∧ (2 : K) • S = (k : K) • S := by
  rw [iffSubmoduleMemIInf, ← P.injectiveInProof_85.eq_iff, W, P.addIdentity_301 M (P.castHomEqIffEq M) e, map_smul, e, mulIdentity_42 M, bIdentity_2 M]; simp [bkImpl]
theorem g0Impl : x ∈ G D K 0 ↔ ∃ c a, finrankLeMinpoly ρ K x = analyticAtIdentity c a 0 0 := ⟨fun h => by
    obtain ⟨c, a, v, S, -, -, e⟩ := P.ex M x
    obtain ⟨rfl, rfl⟩ : v = 0 ∧ S = 0 := by simpa using (P.zModIff M e).1 h
    exact ⟨c, a, e⟩,
  fun ⟨_, _, e⟩ => (P.zModIff M e).2 (by simp)⟩
theorem cartanMatrixIdentity : x ∈ G D K 1 ↔ ∃ v, finrankLeMinpoly ρ K x = analyticAtIdentity 0 0 v 0 := ⟨fun h => by
    obtain ⟨c, a, v, S, -, -, e⟩ := P.ex M x
    exact ⟨v, e.trans ((bIdentity_2 M).2 (by simpa [two_smul, eq_comm] using (P.zModIff M e).1 h))⟩,
  fun ⟨_, e⟩ => (P.zModIff M e).2 (by simp)⟩
theorem univIdentity_2 : x ∈ G D K 2 ↔ ∃ S, finrankLeMinpoly ρ K x = analyticAtIdentity 0 0 0 S := ⟨fun h => by
    obtain ⟨c, a, v, S, -, -, e⟩ := P.ex M x
    obtain ⟨p, q, t, -⟩ := (P.zModIff M e).1 h
    exact ⟨S, e.trans ((bIdentity_2 M).2 ⟨by simpa using p, by simpa using q.symm, by simpa [two_smul] using t, rfl⟩)⟩,
  fun ⟨_, e⟩ => (P.zModIff M e).2 (by simp)⟩
end PbImpl
theorem toAffinePoint : PrimeMatrixCondition := fun _ _ _ _ _ _ P _ _ _ => ⟨P.injectiveInProof_85, fun _ => ⟨fun ⟨x, e⟩ => e ▸ P.ex M x, fun ⟨c, _, v, _, p, q, e⟩ => e ▸ P.gEqInl M c p v q⟩,
  P.mulIdentity_480, fun _ => P.g0Impl M, fun _ => P.cartanMatrixIdentity M, fun _ => P.univIdentity_2 M⟩
end MixedShimura.SiegelModel
