import P.SpecialClosureComplexity.AdicCongruenceSubgroups.IndexDivisors
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.subfieldInProof_3
open Matrix Filter
open L (MvPolynomialIsHomogeneousCondition submoduleIff_3 toCMemIntegralBound matrixInProof_14)
open SpecialClosureComplexity (InlCondition MatrixSubmoduleCondition_5)
open InvariantKernel (matrixInProof_8)
section
variable {n : ℕ} {L : LieLattice n} {K K' : Type} [Field K] [Field K'] {g : GL (Fin n) K}
def toSubmoduleInProof {ι : Type} (R : Type) [CommRing R] (a : ι → ℤ) : ι → R := fun i => a i
theorem den {ι : Type} [Fintype ι] (x : ι → ℚ) : ∃ d : ℕ, 0 < d ∧ ∃ a : ι → ℤ, ∀ i, (a i : ℚ) = d * x i := by
  refine ⟨∏ i, (x i).den, Finset.prod_pos fun i _ => (x i).pos, ?_⟩
  have : ∀ i, ∃ a : ℤ, (a : ℚ) = (∏ i, (x i).den : ℕ) * x i := fun i => by
    obtain ⟨k, e⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    exact ⟨k * (x i).num, by rw [e]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
  choose a h using this
  exact ⟨a, h⟩
theorem submoduleLeP_3 [CharZero K] {U : CoeffConstantZeroCondition n} {P : Submodule K (MatrixMvPolynomialCondition n K)} (h : ∀ a, zeroLocusGt a ∈ U → toSubmoduleInProof K a ∈ P) :
    Submodule.span K ((fun x i => (x i : K)) '' (U : Set (MatrixMvPolynomialCondition n ℚ))) ≤ P := Submodule.span_le.2 (by
  rintro _ ⟨x, m, rfl⟩
  obtain ⟨d, d0, a, e⟩ := den x
  have e1 : zeroLocusGt a = (d : ℚ) • x := funext e
  have e2 : toSubmoduleInProof K a = (d : K) • fun i => (x i : K) := funext fun i => by
    have := congrArg (Rat.cast : ℚ → K) (e i)
    simpa [toSubmoduleInProof] using this
  exact (P.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne' : (d : K) ≠ 0)).1 (e2 ▸ h a (e1 ▸ U.smul_mem _ m)))
theorem eqLocusSubmoduleIffEq [CharZero K] {M : Type} [AddCommGroup M] [Module K M] (f f' : MatrixMvPolynomialCondition n K →ₗ[K] M) (h : ∀ a, f (toSubmoduleInProof K a) = f' (toSubmoduleInProof K a)) (x) :
    f x = f' x := submoduleLeP_3 (U := ⊤) (P := f.eqLocus f') (fun a _ => h a) (submoduleIff_3.2 fun _ => trivial)
theorem algebraMapIdentity_2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : MatrixMvPolynomialCondition n R) : ad L S (f ∘ x) = (ad L R x).map f := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]
theorem toSubmoduleIdentity_3 (R : Type) [CommRing R] (a : MatrixMvPolynomialCondition n ℤ) : ad L R (toSubmoduleInProof R a) = idealEqTop R (ad L ℤ a) := algebraMapIdentity_2 (Int.castRingHom R) a
theorem mulMemZmultiples {a b c : Type} [Fintype b] (R : Type) [CommRing R] (A : Matrix a b ℤ) (B : Matrix b c ℤ) :
    idealEqTop R (A * B) = idealEqTop R A * idealEqTop R B := Matrix.map_mul (f := Int.castRingHom R)
theorem matrixMapIntCastEq {a b : Type} (κ : K →+* K') (A : Matrix a b ℤ) : (idealEqTop K A).map κ = idealEqTop K' A := Matrix.ext fun _ _ => map_intCast κ _
theorem toSubmoduleIdentity_2 {a b : Type} [Fintype b] (κ : K →+* K') (A : Matrix a b K) (x : b → ℤ) : A.map κ *ᵥ toSubmoduleInProof K' x = κ ∘ (A *ᵥ toSubmoduleInProof K x) :=
  funext fun i => by simp [mulVec, dotProduct, map_sum, toSubmoduleInProof]
theorem toSubmoduleIdentity_10 {a b : Type} [Fintype a] [Fintype b] (κ : K →+* K') {g' : Matrix a a K} {g : Matrix b b K} {A B : Matrix a b ℤ} {x}
    (e : (g' * idealEqTop K A) *ᵥ toSubmoduleInProof K x = (idealEqTop K B * g) *ᵥ toSubmoduleInProof K x) : g'.map κ *ᵥ idealEqTop K' A *ᵥ toSubmoduleInProof K' x = idealEqTop K' B *ᵥ g.map κ *ᵥ toSubmoduleInProof K' x := by
  rw [mulVec_mulVec, mulVec_mulVec, ← matrixMapIntCastEq κ A, ← matrixMapIntCastEq κ B, ← Matrix.map_mul, ← Matrix.map_mul, toSubmoduleIdentity_2, toSubmoduleIdentity_2, e]
theorem aevalInProof_4 [CharZero K] {A : FlipCondition n K} (h : ∀ a, A * ad L K (toSubmoduleInProof K a) = ad L K (A *ᵥ toSubmoduleInProof K a) * A) : MvPolynomialIsHomogeneousCondition L A :=
  eqLocusSubmoduleIffEq (LinearMap.mulLeft K A ∘ₗ matrixInProof_14 L K) (LinearMap.mulRight K A ∘ₗ matrixInProof_14 L K ∘ₗ A.mulVecLin) h
theorem valueEqZero_288 [CharZero K] {A : FlipCondition n K} (h : ∀ a, A * idealEqTop K (ad L ℤ a) = idealEqTop K (ad L ℤ a) * A) : A ∈ cenImpl L K :=
  eqLocusSubmoduleIffEq (LinearMap.mulLeft K A ∘ₗ matrixInProof_14 L K) (LinearMap.mulRight K A ∘ₗ matrixInProof_14 L K) fun a => by
    have := h a
    rwa [← toSubmoduleIdentity_3] at this
theorem zMemP_3 [CharZero K] {P : Submodule K (FlipCondition n K)} (h : ∀ z : FlipCondition n ℤ, (∀ a, z * ad L ℤ a = ad L ℤ a * z) → idealEqTop K z ∈ P) :
    ∀ z ∈ cenImpl L K, z ∈ P := fun z m => by
  classical
  have k : ∀ φ : K →ₗ[ℚ] ℚ, (z.map fun t => (φ t : K)) ∈ P := fun φ => by
    obtain ⟨d, d0, w, e⟩ := den fun p : Fin n × Fin n => φ (z p.1 p.2)
    have s : ∀ (x : K) (m : ℤ), φ (m * x) = m * φ x := fun x m => by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    have := h (of fun i j => w (i, j)) fun a => Matrix.ext fun i j => by
      have := congrArg (fun t => (d : ℚ) * φ t) (congrFun₂ (m (toSubmoduleInProof K a)) i j)
      simp only [toSubmoduleIdentity_3, Matrix.mul_apply, map_sum, idealEqTop, Matrix.map_apply, mul_comm (z i _), s, Finset.mul_sum] at this
      apply Int.cast_injective (α := ℚ)
      simp only [Matrix.mul_apply, of_apply, Int.cast_sum, Int.cast_mul, e]
      convert this using 2 <;> ring
    rw [show idealEqTop K (of fun i j => w (i, j)) = (d : K) • z.map fun t => (φ t : K) from Matrix.ext fun i j => by
      simpa [idealEqTop] using congrArg (Rat.cast : ℚ → K) (e (i, j))] at this
    exact (P.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne' : (d : K) ≠ 0)).1 this
  have b := Module.Basis.ofVectorSpace ℚ K
  have e : z = ∑ k ∈ Finset.univ.biUnion fun p : Fin n × Fin n => (b.repr (z p.1 p.2)).support,
      b k • z.map fun t => (b.coord k t : K) := Matrix.ext fun i j =>
    (b.linearCombination_repr (z i j)).symm.trans ((Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
      (fun p : Fin n × Fin n => (b.repr (z p.1 p.2)).support) (Finset.mem_univ (i, j))) _ fun _ _ => by simp).trans
        (by simp [Matrix.sum_apply, Rat.smul_def, mul_comm]))
  rw [e]
  exact sum_mem fun i _ => P.smul_mem _ (k _)
theorem mulIdentity_1231 [CharZero K] {A : FlipCondition n K} (h : ∀ z : FlipCondition n ℤ, (∀ a, z * ad L ℤ a = ad L ℤ a * z) → idealEqTop K z * A = A * idealEqTop K z) :
    ∀ z ∈ cenImpl L K, z * A = A * z := zMemP_3 (P := (LinearMap.mulRight K A).eqLocus (LinearMap.mulLeft K A)) h
theorem mulIff_2 {S : Set (FlipCondition n K)} : g ∈ comapIffValuation_2 S ↔ ∀ z ∈ S, z * g.1 = g.1 * z :=
  ⟨fun h => h.1, fun h => ⟨h, fun z m => Commute.units_inv_right (h z m)⟩⟩
theorem aIdentity_7 {x : MatrixMvPolynomialCondition n K} : g ∈ rangeIdentity_2 x ↔ g.1 *ᵥ x = x :=
  ⟨fun h => h.1, fun h => ⟨h, show g⁻¹.1 *ᵥ x = x by conv_lhs => rw [← h, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩⟩
theorem iffSubmoduleMemIInf : g ∈ G L K ↔ MvPolynomialIsHomogeneousCondition L g.1 ∧ ∀ z ∈ cenImpl L K, z * g.1 = g.1 * z :=
  ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h => ⟨⟨h.1, h.1.fderivIdentity g.mul_inv⟩, mulIff_2.2 h.2⟩⟩
theorem generalLinearGroupMembership [CharZero K] [CharZero K'] (κ : K →+* K') (h : g ∈ G L K) : GeneralLinearGroup.map κ g ∈ G L K' := by
  refine iffSubmoduleMemIInf.2 ⟨aevalInProof_4 (A := g.1.map κ) fun a => ?_, mulIdentity_1231 (A := g.1.map κ) fun z m => ?_⟩
  · rw [toSubmoduleIdentity_2, algebraMapIdentity_2, toSubmoduleIdentity_3, ← matrixMapIntCastEq κ, ← Matrix.map_mul, ← Matrix.map_mul, ← toSubmoduleIdentity_3, (iffSubmoduleMemIInf.1 h).1]
  · rw [← matrixMapIntCastEq κ, ← Matrix.map_mul, ← Matrix.map_mul, (iffSubmoduleMemIInf.1 h).2 _ (valueEqZero_288 fun a => by rw [← mulMemZmultiples, ← mulMemZmultiples, m])]
theorem matrixInProof_835 {v : Val K} {A : FlipCondition n K} (h : matrixInProof_25 v 1 A) : matrixInProof_25 v 1 (A - 1) := by
  rw [sub_eq_add_neg]
  exact h.add fun i j => (v.ν.map_neg _).trans_le (matrixMatrix_2 i j)
end

section
variable {l : ℕ} [Fact l.Prime] {x y : ℚ_[l]} {u w : ℕ → ℤ} {a b c : Type}
theorem mulEqZero {N : ℕ} {z : ℤ} (h : (N : ℤ) ∣ z) : ‖(z : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖ := by
  obtain ⟨k, rfl⟩ := h
  push_cast
  exact (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ k))
theorem cardDistinct {ε : ℝ} (h : 0 < ε) : ∃ N : ℕ, 0 < N ∧ ‖(N : ℚ_[l])‖ < ε := by
  obtain ⟨k, e⟩ := exists_pow_lt_of_lt_one h (Padic.norm_p_lt_one (p := l))
  exact ⟨l ^ k, pow_pos (Fact.out : l.Prime).pos k, by rwa [Nat.cast_pow, norm_pow]⟩
theorem addLeMax_4 {r : ℝ} {z : ℚ_[l]} (h : ‖x‖ ≤ r) (h' : ‖y‖ ≤ r) (e : z = x + y) : ‖z‖ ≤ r :=
  e ▸ (IsUltrametricDist.norm_add_le_max x y).trans (max_le h h')
def matrixInProof_44 (x : ℚ_[l]) (u : ℕ → ℤ) : Prop := ∀ N : ℕ, 0 < N → ‖x - u N‖ ≤ ‖(N : ℚ_[l])‖
theorem matrixInProof_44.continuousAtGt (h : matrixInProof_44 x u) (e : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ u N - w N) : matrixInProof_44 x w := fun N p =>
  addLeMax_4 (h N p) (mulEqZero (e N p)) (by push_cast; ring)
theorem matrixInProof_44.eq (h : matrixInProof_44 x u) (h' : matrixInProof_44 y w) (e : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ u N - w N) : x = y := by
  by_contra d
  obtain ⟨N, p, q⟩ := cardDistinct (l := l) (norm_pos_iff.2 (sub_ne_zero.2 d))
  exact q.not_ge (addLeMax_4 (h.continuousAtGt e N p) ((norm_neg _).trans_le (h' N p)) (by ring))
theorem matrixInProof_44.ackMembership (h : matrixInProof_44 x u) : ‖x‖ ≤ 1 :=
  addLeMax_4 ((h 1 one_pos).trans (by simp)) (IsUltrametricDist.norm_intCast_le_one _ (u 1)) (by ring)
theorem pairDualPair (z : ℤ) : matrixInProof_44 (z : ℚ_[l]) fun _ => z := fun N _ => by simp
theorem matrixInProof_44.mul (h : matrixInProof_44 x u) (h' : matrixInProof_44 y w) : matrixInProof_44 (x * y) fun N => u N * w N := fun N p =>
  addLeMax_4 (x := x * (y - (w N : ℚ_[l]))) (y := (x - (u N : ℚ_[l])) * (w N : ℚ_[l]))
    ((norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) h.ackMembership).trans (h' N p)))
    ((norm_mul _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (h N p)))
    (by push_cast; ring)
theorem matrixInProof_44.mprInProof [Fintype a] {x : a → ℚ_[l]} {u : a → ℕ → ℤ} (h : ∀ i, matrixInProof_44 (x i) (u i)) : matrixInProof_44 (∑ i, x i) fun N => ∑ i, u i N := fun N p => by
  rw [Int.cast_sum, ← Finset.sum_sub_distrib]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => h i N p
theorem existsMatrix_32 (h : ∀ N : ℕ, 0 < N → ∀ N' : ℕ, N' ∣ N → (N' : ℤ) ∣ u N' - u N) : ∃ x : ℚ_[l], matrixInProof_44 x u := by
  have k : ∀ N : ℕ, 0 < N → ∀ k ≥ N, ‖(u k.factorial : ℚ_[l]) - u N‖ ≤ ‖(N : ℚ_[l])‖ := fun N p k q => by
    rw [norm_sub_rev, ← Int.cast_sub]
    exact mulEqZero (h _ k.factorial_pos N (Nat.dvd_factorial p q))
  obtain ⟨x, t⟩ := cauchySeq_tendsto_of_complete (u := fun k : ℕ => (u k.factorial : ℚ_[l])) (Metric.cauchySeq_iff.2 fun ε e => by
    obtain ⟨N, p, q⟩ := cardDistinct (l := l) e
    refine ⟨N, fun i hi j hj => lt_of_le_of_lt ?_ q⟩
    rw [dist_eq_norm]
    exact addLeMax_4 (k N p i hi) ((norm_neg _).trans_le (k N p j hj)) (by ring))
  exact ⟨x, fun N p => le_of_tendsto (t.sub_const _).norm (eventually_atTop.2 ⟨N, k N p⟩)⟩
def AlgebraicNumbersAddMonoidEndData (x : a → ℚ_[l]) (u : ℕ → a → ℤ) : Prop := ∀ i, matrixInProof_44 (x i) fun N => u N i
def matrixInProof_19 (A : Matrix a b ℚ_[l]) (u : ℕ → Matrix a b ℤ) : Prop := ∀ i j, matrixInProof_44 (A i j) fun N => u N i j
theorem matrixGtB (A : Matrix a b ℤ) : matrixInProof_19 (idealEqTop ℚ_[l] A) fun _ => A := fun _ _ => pairDualPair _
variable {A A' : Matrix a b ℚ_[l]} {s s' : ℕ → Matrix a b ℤ}
theorem matrixInProof_19.eq (h : matrixInProof_19 A s) (h' : matrixInProof_19 A' s') (e : ∀ N : ℕ, 0 < N → ∀ i j, (N : ℤ) ∣ (s N - s' N) i j) : A = A' :=
  Matrix.ext fun i j => (h i j).eq (h' i j) fun N p => e N p i j
theorem matrixInProof_19.mul [Fintype b] {B : Matrix b c ℚ_[l]} {t} (h : matrixInProof_19 A s) (h' : matrixInProof_19 B t) : matrixInProof_19 (A * B) fun N => s N * t N :=
  fun i j => matrixInProof_44.mprInProof fun k => (h i k).mul (h' k j)
theorem matrixInProof_19.inlIdentity [Fintype b] (h : matrixInProof_19 A s) (z : b → ℤ) : AlgebraicNumbersAddMonoidEndData (A *ᵥ toSubmoduleInProof _ z) fun N => s N *ᵥ z :=
  fun i => matrixInProof_44.mprInProof fun k => (h i k).mul (pairDualPair (z k))
theorem AlgebraicNumbersAddMonoidEndData.ad {n : ℕ} (L : LieLattice n) {x : MatrixMvPolynomialCondition n ℚ_[l]} {u} (h : AlgebraicNumbersAddMonoidEndData x u) : matrixInProof_19 (ad L _ x) fun N => ad L ℤ (u N) := fun i j => by
  simp only [PureShimura.ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_id]
  exact matrixInProof_44.mprInProof fun k => (h k).mul (pairDualPair _)
end

variable {D D' : Dt} {Γ : Type} [Group Γ] {ρ : Γ → ℕ → FlipCondition D.n ℤ} {ρ' : Γ → ℕ → FlipCondition D'.n ℤ} {l : ℕ} [Fact l.Prime]
  {ϱ : Γ →* SubsemiringDepSubringCondition D.n l} {realInProof_38 : Γ →* SubsemiringDepSubringCondition D'.n l}
theorem ex (l : ℕ) [Fact l.Prime] (h : InlCondition D ρ) : ∃ ϱ : Γ →* SubsemiringDepSubringCondition D.n l, StarIdentityConstantCoeffCondition ρ ϱ := by
  have : ∀ g i j, ∃ x : ℚ_[l], matrixInProof_44 x fun N => ρ g N i j := fun g i j => existsMatrix_32 fun N p N' q => ((h g).2 N p).2.1 N' q i j
  choose m₀ hm₀ using this
  obtain ⟨m, hm⟩ : ∃ m : Γ → FlipCondition D.n ℚ_[l], ∀ g, matrixInProof_19 (m g) (ρ g) := ⟨m₀, hm₀⟩
  have o : idealEqTop ℚ_[l] (1 : FlipCondition D.n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  let f : Γ →* FlipCondition D.n ℚ_[l] := ⟨⟨m, ((hm 1).eq (matrixGtB 1) fun N p => ((h 1).2 N p).1).trans o⟩,
    fun g g' => (hm _).eq ((hm g).mul (hm g')) fun N p => ((h g).2 N p).2.2.1 g'⟩
  have k : ∀ g, matrixInProof_25 (subIffIdeal l) 1 (m g) ∧ matrixInProof_25 (subIffIdeal l) |‖(3 : ℚ_[l])‖| (m g - 1) := fun g => ⟨fun i j => (hm g i j).ackMembership, fun i j => by
    rw [abs_norm, ← o]
    exact (addLeMax_4 (hm g i j 3 three_pos) (mulEqZero ((h g).1 i j)) (by
      simp only [idealEqTop, Matrix.sub_apply, Matrix.map_apply, Int.cast_sub]; ring)).trans_eq (by simp)⟩
  refine ⟨f.toHomUnits, fun g => ⟨⟨iffSubmoduleMemIInf.2 ⟨aevalInProof_4 (A := m g) fun a => ?_, mulIdentity_1231 (A := m g) fun z q => ?_⟩, k g, k g⁻¹⟩,
    fun N p i j => hm g i j N p⟩⟩
  · rw [toSubmoduleIdentity_3]
    exact ((hm g).mul (matrixGtB _)).eq ((((hm g).inlIdentity a).ad D.L).mul (hm g)) fun N p => ((h g).2 N p).2.2.2.1 a
  · exact (((hm g).mul (matrixGtB z)).eq ((matrixGtB z).mul (hm g)) fun N p => ((h g).2 N p).2.2.2.2 z fun a _ =>
      ⟨trivial, fun b _ => by rw [mulVec_mulVec, q, mulVec_mulVec]⟩).symm
variable (h : StarIdentityConstantCoeffCondition ρ ϱ) (v : valuationSubringInProof l) (g : Γ) {U : CoeffConstantZeroCondition D.n}
include h
theorem polynomialEqMatrix : matrixInProof_19 (ϱ g).1 (ρ g) := fun i j N p => (h g).2 N p i j
theorem int : matrixInProof_25 v.toVal 1 (matrixValuationSubring v (ϱ g)).1 := fun i j => (v.nm _).trans_le (polynomialEqMatrix h g i j).ackMembership
theorem kroneckerMapEqTrace : matrixValuationSubring v (ϱ g) ∈ mvPolynomialInProof_23 D.L v.toVal 1 := by
  have k : ∀ g, matrixInProof_25 v.toVal 1 (matrixValuationSubring v (ϱ g)).1 ∧ matrixInProof_25 v.toVal |1| ((matrixValuationSubring v (ϱ g)).1 - 1) := fun g =>
    ⟨int h v g, by rw [abs_one]; exact matrixInProof_835 (int h v g)⟩
  have := k g⁻¹
  rw [map_inv, map_inv] at this
  exact ⟨generalLinearGroupMembership v.κ (h g).1.1, k g, this⟩
theorem aevalEqU (f : MatrixSubmoduleCondition_5 U (ρ g)) : ∀ a ∈ integralBound U, (matrixValuationSubring v (ϱ g)).1 *ᵥ a = a :=
  submoduleLeP_3 (K := ℂ) (P := (matrixValuationSubring v (ϱ g)).1.mulVecLin.eqLocus LinearMap.id) fun a m => (toSubmoduleIdentity_2 v.κ (ϱ g).1 a).trans (funext fun i =>
    (congrArg v.κ (((polynomialEqMatrix h g).inlIdentity a i).eq (pairDualPair (a i)) fun N p => f N p a m i)).trans (map_intCast _ _))
theorem aevalIff_3 (f : SupportMonomialCondition (ρ g) U U) : ∀ a ∈ integralBound U, (matrixValuationSubring v (ϱ g)).1 *ᵥ a ∈ integralBound U :=
  submoduleLeP_3 (K := ℂ) (P := (integralBound U).comap (matrixValuationSubring v (ϱ g)).1.mulVecLin) fun a m => by
    have k : (ϱ g).1 *ᵥ toSubmoduleInProof _ a ∈ Submodule.span ℚ_[l] ((fun x i => (x i : ℚ_[l])) '' (U : Set (MatrixMvPolynomialCondition D.n ℚ))) := by
      refine (Submodule.closed_of_finiteDimensional _).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
      obtain ⟨N, p, q⟩ := cardDistinct (l := l) e
      obtain ⟨b, b1Impl, b2Impl⟩ := f N p a m
      refine ⟨_, Submodule.subset_span ⟨zeroLocusGt b, b1Impl, rfl⟩, (dist_pi_lt_iff e).2 fun i => lt_of_le_of_lt ?_ q⟩
      rw [dist_eq_norm]
      exact addLeMax_4 ((polynomialEqMatrix h g).inlIdentity a i N p) (mulEqZero (b2Impl i)) (by simp [zeroLocusGt])
    show (ϱ g).1.map v.κ *ᵥ toSubmoduleInProof ℂ a ∈ integralBound U
    rw [toSubmoduleIdentity_2]
    exact toCMemIntegralBound.2 fun φ => submoduleIff_3.1 k (φ.comp v.κ.toRatAlgHom.toLinearMap)
theorem prodEqZero (h' : StarIdentityConstantCoeffCondition ρ' realInProof_38) {β} (f : AdelicGaloisAction.MatrixCastCondition_2 (ρ g) (ρ' g) U β β) :
    ∀ a ∈ integralBound U, (matrixValuationSubring v (realInProof_38 g)).1 *ᵥ matrixInProof_8 β *ᵥ a = matrixInProof_8 β *ᵥ (matrixValuationSubring v (ϱ g)).1 *ᵥ a := by
  obtain ⟨d, A, B, d0, a1, b1Impl, f⟩ := f
  have k : ∀ A : Matrix _ _ ℤ, A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β → idealEqTop ℂ A = (d : ℂ) • matrixInProof_8 β := fun A e =>
    Matrix.ext fun i j => by simpa [idealEqTop, matrixInProof_8] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)
  refine submoduleLeP_3 (K := ℂ) (P := ((matrixValuationSubring v (realInProof_38 g)).1.mulVecLin ∘ₗ (matrixInProof_8 β).mulVecLin).eqLocus
    ((matrixInProof_8 β).mulVecLin ∘ₗ (matrixValuationSubring v (ϱ g)).1.mulVecLin)) fun a m => ?_
  have e : ((realInProof_38 g).1 * idealEqTop _ A) *ᵥ toSubmoduleInProof _ a = (idealEqTop _ B * (ϱ g).1) *ᵥ toSubmoduleInProof ℚ_[l] a := funext fun i =>
    (((polynomialEqMatrix h' g).mul (matrixGtB A)).inlIdentity a i).eq (((matrixGtB B).mul (polynomialEqMatrix h g)).inlIdentity a i) fun N p => by
      have := f N p a m i
      rwa [sub_mulVec] at this
  have e' := toSubmoduleIdentity_10 v.κ e
  rw [k A a1, k B b1Impl, smul_mulVec, smul_mulVec, mulVec_smul] at e'
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℂ) ≠ 0) e'
omit h
theorem mvPolynomialIffHyperfilter : SubringCharZeroCondition_2 := fun _ _ _ _ l _ v r => (ex l r).imp fun _ h => ⟨h, fun g => ⟨kroneckerMapEqTrace h v g, fun _ =>
  ⟨fun f a m => aIdentity_7.2 (aevalEqU h v g f a m), aevalIff_3 h v g, fun _ _ _ _ h' f => prodEqZero h v g h' f⟩⟩⟩
end PureShimura.AdicIndexBounds.subfieldInProof_3
