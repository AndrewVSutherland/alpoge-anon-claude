import P.PadicFrobeniusMethod.FrobeniusEigenvalues.TailGt

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.NumberFieldLamCondition
open Matrix Polynomial Module LieAlgebra LieModule LieSubalgebra

variable {ι R k K : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field k] [Field K] {c : ι → Matrix ι ι ℤ}
variable {P P' A B g δ : Matrix ι ι k} {d : ι → k} {v : ι → k}
theorem detNeZero_2 (P : Matrix ι ι R) (u : ι → R) : P *ᵥ u = ∑ j, u j • Pᵀ j := by ext; simp [mulVec, dotProduct, mul_comm]
theorem co (e : P * P' = 1) (h : A * P = P * diagonal d) {μ} (z : A *ᵥ v = μ • v) {i} (n : (P' *ᵥ v) i ≠ 0) : d i = μ := by
  have := congrFun (congrArg (P' *ᵥ ·) z) i
  simp only [mulVec_mulVec] at this
  rw [← mul_one A, ← e, ← mul_assoc, ← mul_assoc, valuationIdentity_10 e h, ← mulVec_mulVec, mulVec_diagonal, mulVec_smul] at this
  exact mul_right_cancel₀ n this
theorem optionEquivLeftCoeff (e : P * P' = 1) (h : A * P = P * diagonal d) {μ} (z : ∀ i, (P' *ᵥ v) i ≠ 0 → d i = μ) : A *ᵥ v = μ • v := by
  rw [← one_mulVec v, ← e, ← mulVec_mulVec, mulVec_mulVec, h, ← mulVec_mulVec, ← mulVec_smul]
  refine congrArg _ (funext fun i => (mulVec_diagonal _ _ i).trans ?_)
  by_cases n : (P' *ᵥ v) i = 0
  · simp [n]
  · rw [z i n]; rfl
theorem aEqB_38 (e : P * P' = 1) (h : ∀ i, A *ᵥ Pᵀ i = B *ᵥ Pᵀ i) : A = B :=
  (IsUnit.of_mul_eq_one P' e).mul_right_cancel (Matrix.ext fun a i => congrFun (h i) a)
theorem aevalIffEval_3 (e : P * P' = 1) (h : A * P = P * diagonal d) {p : k[X]} : aeval A p = 0 ↔ ∀ i, p.eval (d i) = 0 :=
  ⟨fun z i => (evalGt e (aevalEqDiagonal_2 h p)).1 (by rw [z, zero_mulVec]), fun z => aEqB_38 e fun i => by rw [(evalGt e (aevalEqDiagonal_2 h p)).2 (z i), zero_mulVec]⟩
theorem endIsSemisimpleOfSquarefreeAevalEq {p : k[X]} (s : p.Separable) (z : aeval A p = 0) : SubringCoeffCondition A :=
  End.isSemisimple_of_squarefree_aeval_eq_zero s.squarefree ((aeval_algHom_apply toLinAlgEquiv' _ _).trans (by rw [z, map_zero]))
theorem separableProdXSubCIffUniv (e : P * P' = 1) (h : A * P = P * diagonal d) : SubringCoeffCondition A := by
  classical
  exact endIsSemisimpleOfSquarefreeAevalEq (separable_prod_X_sub_C_iff'.2 fun _ _ _ _ => id : (∏ μ ∈ Finset.univ.image d, (X - C μ)).Separable)
    ((aevalIffEval_3 e h).2 fun i => by rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (by simp))
theorem SubringCoeffCondition.cardEqLinearMap (s : SubringCoeffCondition A) {N : ℕ} (z : A ^ N *ᵥ v = 0) : A *ᵥ v = 0 := by
  simpa using End.mem_eigenspace_iff.1 ((s.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace 0).le
    ((End.mem_maxGenEigenspace _ 0 v).2 ⟨N, by rwa [zero_smul, sub_zero, ← toLin'_pow, toLin'_apply]⟩))
theorem finrankBound_76 [Algebra K k] (U : Submodule K (ι → K)) : finrank k (ex k U) ≤ finrank K U := by
  let β := finBasis K U
  have l : ex k U ≤ .span k (Set.range fun j => algebraMap K k ∘ (β j).1) := sumLeCard fun x m => by
    rw [show algebraMap K k ∘ x = ∑ j, β.repr ⟨x, m⟩ j • algebraMap K k ∘ (β j).1 by
      ext i
      refine (congrArg (algebraMap K k) (congrFun (congrArg Subtype.val (β.sum_repr ⟨x, m⟩)) i).symm).trans ?_
      simp [Algebra.smul_def, -Basis.sum_repr]]
    exact sum_mem fun j _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact (Submodule.finrank_mono l).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
section
variable {U : Submodule k (ι → k)} {Ω : Set (Matrix ι ι k)}
def submoduleInProof_302 (Ω : Set (Matrix ι ι k)) (S : Set (ι → k)) : Submodule k (ι → k) := .span k {v | ∃ ω ∈ Ω, ∃ x ∈ S, v = ω *ᵥ x}
theorem submoduleLeW_3 {S} {W : Submodule k (ι → k)} (h : ∀ ω ∈ Ω, ∀ x ∈ S, ω *ᵥ x ∈ W) : submoduleInProof_302 Ω S ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨ω, a, x, b, rfl⟩; exact h ω a x b)
theorem aevalIdentity_681 (h : B * A = A * B) (p : k[X]) : B * aeval A p = aeval A p * B := by
  rw [aeval_eq_sum_range]; exact Commute.sum_right _ _ _ fun i _ => (Commute.pow_right h i).smul_right _
variable (sp : ⊤ ≤ submoduleInProof_302 Ω U) (cm : ∀ ω ∈ Ω, ω * A = A * ω) (st : ∀ x ∈ U, A *ᵥ x ∈ U)
include st
theorem aevalIdentity_523 (p : k[X]) (x : U) : aeval A p *ᵥ x.1 = (aeval (A.mulVecLin.restrict st) p x).1 := by
  have : ∀ m : ℕ, A ^ m *ᵥ x.1 = ((A.mulVecLin.restrict st ^ m) x).1 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_succ', ← mulVec_mulVec, ih]; rfl
  simp [aeval_eq_sum_range, sum_mulVec, smul_mulVec, this]
include sp cm
theorem natDegreeEqPolynomial : ∃ f : k[X], f.Monic ∧ f.natDegree = finrank k U ∧ aeval A f = 0 :=
  ⟨_, (A.mulVecLin.restrict st).charpoly_monic, LinearMap.charpoly_natDegree _, ext_iff_mulVec.2 fun v => (submoduleLeW_3
    (W := LinearMap.ker (mulVecLin _)) (fun ω a x b => by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, ← aevalIdentity_681 (cm ω a), ← mulVec_mulVec, aevalIdentity_523 st _ ⟨x, b⟩,
        LinearMap.aeval_self_charpoly]
      exact mulVec_zero _) (sp trivial)).trans (zero_mulVec v).symm⟩
theorem mulEqCard {N : ℕ} (z : A ^ N *ᵥ v = 0) : v ∈ submoduleInProof_302 Ω {x | x ∈ U ∧ ∃ M : ℕ, A ^ M *ᵥ x = 0} := by
  obtain ⟨q, q1Impl, q2Impl⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ A.charpoly_monic.ne_zero 0
  generalize rootMultiplicity 0 A.charpoly = M at q1Impl
  rw [C_0, sub_zero] at q1Impl q2Impl
  obtain ⟨a, b, e⟩ := (irreducible_X.coprime_iff_not_dvd.2 q2Impl).pow_left (m := N)
  have : aeval A (b * q) *ᵥ v = v := by
    have := congrArg (aeval A · *ᵥ v) e
    simpa [add_mulVec, ← mulVec_mulVec, z] using this
  rw [← this]
  refine submoduleLeW_3 (W := Submodule.comap (mulVecLin _) (submoduleInProof_302 Ω {x | x ∈ U ∧ ∃ M : ℕ, A ^ M *ᵥ x = 0})) (fun ω s x t => Submodule.subset_span ⟨ω, s, aeval A (b * q) *ᵥ x,
    ⟨aevalIdentity_523 st _ ⟨x, t⟩ ▸ Subtype.prop _, M, ?_⟩, ?_⟩) (sp trivial)
  · rw [mulVec_mulVec, ← aeval_X_pow (R := k), ← map_mul, mul_left_comm, ← q1Impl, map_mul, aeval_self_charpoly, mul_zero, zero_mulVec]
  · rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, aevalIdentity_681 (cm ω s)]
end

variable (h : StarIdentityConstantCoeffCondition c) [CharZero k] [CharZero K]
include h
theorem StarIdentityConstantCoeffCondition.depIdentity_8 (r : ∀ x, B * matrixInProof_158 c k x = matrixInProof_158 c k x * B) (x) : matrixInProof_158 c k (B *ᵥ x) = B * matrixInProof_158 c k x := ext_iff_mulVec.2 fun y => by
  rw [h.alt, mulVec_mulVec, ← r, ← mulVec_mulVec, ← mulVec_mulVec, h.alt k x, mulVec_neg]
theorem StarIdentityConstantCoeffCondition.arithmeticEqMvPolynomial (x y z : ι → R) : matrixInProof_158 c R x *ᵥ matrixInProof_158 c R y *ᵥ z = matrixInProof_158 c R (matrixInProof_158 c R x *ᵥ y) *ᵥ z + matrixInProof_158 c R y *ᵥ matrixInProof_158 c R x *ᵥ z := by
  rw [h.colIdentity, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]
theorem StarIdentityConstantCoeffCondition.cenImpl (S : k → Set (ι → k)) (sp : Submodule.span k (⋃ μ, S μ) = ⊤)
    (cm : ∀ μ ν, μ ≠ ν → ∀ u ∈ S μ, ∀ v ∈ S ν, matrixInProof_158 c k u *ᵥ v = 0) : ∃ (ω P P' : Matrix ι ι k) (d : ι → k), P * P' = 1 ∧
      (∀ i, Pᵀ i ∈ S (d i)) ∧ (∀ μ, ∀ v ∈ S μ, ω *ᵥ v = μ • v) ∧ ∀ x, ω * matrixInProof_158 c k x = matrixInProof_158 c k x * ω := by
  obtain ⟨P, P', e, m⟩ := linearIndependentMemSubmodule sp
  choose d m using fun i => Set.mem_iUnion.1 (m i)
  obtain ⟨ω, f⟩ : ∃ ω, ∀ i, ω *ᵥ Pᵀ i = d i • Pᵀ i := ⟨P * diagonal d * P', (scalarColumnImageEqToReal _ _ _).1 (by rw [mul_assoc, mul_eq_one_comm.1 e, mul_one])⟩
  have a : ∀ l, matrixInProof_158 c k (Pᵀ l) * ω = d l • matrixInProof_158 c k (Pᵀ l) := fun l => aEqB_38 e fun i => by
    rw [← mulVec_mulVec, f, mulVec_smul, smul_mulVec]
    exact (eq_or_ne (d l) (d i)).elim (fun p => by rw [p]) fun p => by rw [cm _ _ p _ (m l) _ (m i), smul_zero, smul_zero]
  have b : ∀ μ w, (∀ l, d l ≠ μ → matrixInProof_158 c k (Pᵀ l) *ᵥ w = 0) → ω *ᵥ w = μ • w := fun μ w p => sub_eq_zero.1 (h.inj _ (aEqB_38 e fun l => by
    rw [zero_mulVec]
    refine h.equivPerm ?_
    rw [mulVec_sub, mulVec_mulVec, a, smul_mulVec, mulVec_smul, ← sub_smul]
    exact smul_eq_zero.2 ((eq_or_ne (d l) μ).imp sub_eq_zero.2 (p l))))
  refine ⟨ω, P, P', d, e, m, fun μ v p => b μ v fun l q => cm _ _ q _ (m l) _ p, fun x => ?_⟩
  rw [← one_mulVec x, ← e, ← mulVec_mulVec, detNeZero_2, matrixIdentity_243, map_sum]
  refine Commute.sum_right _ _ _ fun l _ => ?_
  rw [map_smul]
  refine Commute.smul_right (((a l).trans (aEqB_38 e fun i => ?_)).symm :) _
  rw [smul_mulVec, ← mulVec_mulVec]
  refine (b _ _ fun j q => (eq_or_ne (d l) (d i)).elim (fun p => ?_) fun p => by rw [cm _ _ p _ (m l) _ (m i), mulVec_zero]).symm
  rw [h.arithmeticEqMvPolynomial, cm _ _ q _ (m j) _ (m l), cm _ _ (p ▸ q) _ (m j) _ (m i), matrixIdentity_243, map_zero, zero_mulVec, mulVec_zero, add_zero]
theorem StarIdentityConstantCoeffCondition.matrixAlgebraMap_9 [Algebra K k] [IsAlgClosed k] {𝔱 : Submodule K (ι → K)} (differentiableOnIdentity : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, matrixInProof_158 c K a *ᵥ b = 0)
    (inlEqMvPolynomial : ∀ x, (∀ a ∈ 𝔱, matrixInProof_158 c K a *ᵥ x ∈ 𝔱) → x ∈ 𝔱) {a} (m : a ∈ 𝔱) : SubringCoeffCondition ((matrixInProof_158 c K a).map (algebraMap K k)) := by
  obtain ⟨P, P', d, e, f, -⟩ := h.wbImpl (ex k 𝔱) (h.matrixSubring_4 differentiableOnIdentity) fun x p => iffSubtypeExistsLeftInverseOf.2 fun φ => inlEqMvPolynomial _ fun a q => by
    rw [← algebraMapIdentity_35, algebraMapIdentity_2]; exact iffSubtypeExistsLeftInverseOf.1 (p _ (algebraMapMembership_6 q)) φ
  rw [algebraMapIdentity_2]; exact separableProdXSubCIffUniv e (f ⟨_, algebraMapMembership_6 m⟩)
theorem StarIdentityConstantCoeffCondition.engelIffMatrix {x v : nonUnitalNonAssocRingLeftDistrib h K} : v ∈ engel K x ↔ ∃ M : ℕ, matrixInProof_158 c K x ^ M *ᵥ v = 0 :=
  (mem_engel_iff K x v).trans (exists_congr fun M => Eq.congr_left (LinearMap.congr_fun (toLin'_pow (matrixInProof_158 c K x) M).symm v))
theorem StarIdentityConstantCoeffCondition.hminImpl [Algebra K k] [IsAlgClosed k] {U : Submodule K (ι → K)} {Ω : Set (Matrix ι ι K)} (sp : ⊤ ≤ submoduleInProof_302 Ω U)
    (cm : ∀ ω ∈ Ω, ∀ x, ω * matrixInProof_158 c K x = matrixInProof_158 c K x * ω) (sub : ∀ x ∈ U, ∀ y ∈ U, matrixInProof_158 c K x *ᵥ y ∈ U) {a}
    (s : SubringCoeffCondition (matrixInProof_158 c K a)) (st : ∀ y ∈ U, matrixInProof_158 c K a *ᵥ y ∈ U) : ∃ x, (∀ y ∈ U, matrixInProof_158 c K x *ᵥ y ∈ U) ∧ matrixInProof_158 c K x *ᵥ a = 0 ∧
      SubringCoeffCondition ((matrixInProof_158 c K x).map (algebraMap K k)) ∧ ∀ b b', matrixInProof_158 c K x *ᵥ b = 0 → matrixInProof_158 c K x *ᵥ b' = 0 → matrixInProof_158 c K b *ᵥ b' = 0 := by
  let U' : LieSubalgebra K (nonUnitalNonAssocRingLeftDistrib h K) := ⟨U, fun a b => sub _ a _ b⟩
  let Z : LieSubalgebra K (nonUnitalNonAssocRingLeftDistrib h K) := U'.normalizer ⊓ ⟨LinearMap.ker (matrixInProof_158 c K a).mulVecLin, fun {x y} p q =>
    (h.arithmeticEqMvPolynomial a x y).trans (by rw [show matrixInProof_158 c K a *ᵥ x = 0 from p, show matrixInProof_158 c K a *ᵥ y = 0 from q, matrixIdentity_243, map_zero, mulVec_zero, add_zero]; exact zero_mulVec _)⟩
  have posOfNeZero : a ∈ Z := ⟨(mem_normalizer_iff U' a).2 st, h.fderivIdentity_5 a⟩
  obtain ⟨x, subringInProof_101, aevalEqZero⟩ : ∃ x ∈ Z, ∀ y ∈ Z, finrank K (engel K x) ≤ finrank K (engel K y) :=
    ⟨_, Function.argminOn_mem (fun x : nonUnitalNonAssocRingLeftDistrib h K => finrank K (engel K x)) Z ⟨a, posOfNeZero⟩, fun y p =>
      Function.argminOn_le (fun x : nonUnitalNonAssocRingLeftDistrib h K => finrank K (engel K x)) _ p⟩
  have xU := (mem_normalizer_iff U' x).1 subringInProof_101.1
  have xa : matrixInProof_158 c K x *ᵥ a = 0 := h.equivPerm subringInProof_101.2
  have en := engelBound Z subringInProof_101 aevalEqZero
  have placeInProof_3 : ∀ v ∈ engel K x, matrixInProof_158 c K a *ᵥ v = 0 := fun v p =>
    (h.engelIffMatrix.1 (en a posOfNeZero (h.engelIffMatrix.2 ⟨1, by rwa [pow_one]⟩) p)).elim fun _ => s.cardEqLinearMap
  let E : LieSubmodule K ↥(Z ⊓ engel K x) (nonUnitalNonAssocRingLeftDistrib h K) := ⟨(engel K x).toSubmodule, fun {u _} p => (engel K x).lie_mem u.2.2 p⟩
  have : LieModule.IsNilpotent ↥(Z ⊓ engel K x) E := (isNilpotent_iff_forall' (R := K)).2 fun u =>
    End.isNilpotent_iff_of_finite.2 fun v => ((mem_engel_iff K _ _).1 (en _ u.2.1 u.2.2 v.2)).imp fun M p =>
      Subtype.ext ((LieSubmodule.coe_toEnd_pow K _ _ E u v M).trans p)
  obtain ⟨N, hN⟩ := (LieSubmodule.isNilpotent_iff_exists_self_le_ucs E).1 this
  have w : ∀ j, ∀ v ∈ (⊥ : LieSubmodule K ↥(Z ⊓ engel K x) (nonUnitalNonAssocRingLeftDistrib h K)).ucs j, (∀ ω ∈ Ω, (ω *ᵥ v : nonUnitalNonAssocRingLeftDistrib h K) ∈
      (⊥ : LieSubmodule K ↥(Z ⊓ engel K x) (nonUnitalNonAssocRingLeftDistrib h K)).ucs j) ∧ ∀ z ∈ engel K x, matrixInProof_158 c K z ^ j *ᵥ v = 0 := fun j => by
    induction j with
    | zero => rintro _ rfl; exact ⟨fun ω _ => mulVec_zero ω, fun _ _ => mulVec_zero _⟩
    | succ j ih =>
      simp only [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer]
      refine fun v p => ⟨fun ω q u => (congrArg (· ∈ _) ?_).mp ((ih _ (p u)).1 ω q), fun z q => ?_⟩
      · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (cm ω q u.1)).trans (mulVec_mulVec _ _ _).symm)
      refine (mulVec_mulVec _ _ _).symm.trans ((ih (matrixInProof_158 c K z *ᵥ v) ?_).2 z q)
      obtain ⟨M, hM⟩ := h.engelIffMatrix.1 q
      refine submoduleLeW_3 (W := Submodule.comap ((mulVecBilin K K).flip v ∘ₗ matrixInProof_311 c K) ((⊥ : LieSubmodule K ↥(Z ⊓ engel K x) (nonUnitalNonAssocRingLeftDistrib h K)).ucs j).toSubmodule) (fun ω r u t => ?_)
        (mulEqCard sp (fun ω r => cm ω r x) xU hM)
      have t' := h.engelIffMatrix.2 t.2
      exact (congrArg (· ∈ _) ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) (h.depIdentity_8 (cm ω r) u).symm))).mp
        ((ih _ (p ⟨u, ⟨U'.le_normalizer t.1, placeInProof_3 u t'⟩, t'⟩)).1 ω r)
  have : (engel K x).IsCartanSubalgebra := ⟨isNilpotent_of_forall_le_engel _ fun z p v q => h.engelIffMatrix.2 ⟨N, (w N v (hN q)).2 z p⟩,
    normalizer_engel K x⟩
  have differentiableOnIdentity : ∀ b ∈ engel K x, ∀ b' ∈ engel K x, matrixInProof_158 c K b *ᵥ b' = 0 := fun b p b' q =>
    congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨b, p⟩ ⟨b', q⟩)
  exact ⟨x, xU, xa, h.matrixAlgebraMap_9 (𝔱 := (engel K x).toSubmodule) differentiableOnIdentity (fun y p => (normalizer_engel K x).le ((mem_normalizer_iff' (engel K x) y).2 p))
    (self_mem_engel K x), fun b b' p q => differentiableOnIdentity b (h.engelIffMatrix.2 ⟨1, by rwa [pow_one]⟩) b' (h.engelIffMatrix.2 ⟨1, by rwa [pow_one]⟩)⟩
omit h in
theorem minpolyIdentity [Algebra K k] {μ : k} {p q : K[X]} (i : IsIntegral K μ) (e : aeval μ p = aeval μ q) : p %ₘ minpoly K μ = q %ₘ minpoly K μ :=
  modByMonic_eq_of_dvd_sub (minpoly.monic i) (minpoly.dvd K μ (by rw [map_sub, e, sub_self]))
theorem StarIdentityConstantCoeffCondition.hspImpl [Algebra K k] [IsAlgClosed k] [IsGalois K k] {ω : Matrix ι ι K} (cm : ∀ x, ω * matrixInProof_158 c K x = matrixInProof_158 c K x * ω)
    (algebraMapInProof_184 : SubringCoeffCondition (ω.map (algebraMap K k))) {a} (s : SubringCoeffCondition ((matrixInProof_158 c K a).map (algebraMap K k))) {f : K[X]} (z : aeval (matrixInProof_158 c K a) f = 0)
    (oneLtLog : ∀ (μ α : k) (v : ι → k), v ≠ 0 → ω.map (algebraMap K k) *ᵥ v = μ • v → aeval α f = 0 → ∃ p : K[X], aeval μ p = α) :
    ∃ y, (∃ s : Finset ℤ, aeval (matrixInProof_158 c K y) (∏ i ∈ s, (X - C i : ℤ[X])) = 0) ∧ ∀ b, matrixInProof_158 c K a *ᵥ b = 0 ↔ matrixInProof_158 c K y *ᵥ b = 0 := by
  classical
  set φ := algebraMap K k
  have valuationBound_23 : ∀ x, ω.map φ * matrixInProof_158 c k x = matrixInProof_158 c k x * ω.map φ := fun x =>
    sumLeCard (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft k (ω.map φ) ∘ₗ matrixInProof_311 c k) (LinearMap.mulRight k (ω.map φ) ∘ₗ matrixInProof_311 c k))
      (fun x _ => show _ * matrixInProof_158 c k _ = matrixInProof_158 c k _ * _ by simpa only [Matrix.map_mul, algebraMapIdentity_2] using congrArg (Matrix.map · φ) (cm x))
      (iffSubtypeExistsLeftInverseOf.2 fun _ => trivial)
  obtain ⟨P, P', d, e, g⟩ := mulEqDiagonal_4 ![ω.map φ, (matrixInProof_158 c K a).map φ] (by simp [Fin.forall_fin_two, algebraMapIdentity_2, valuationBound_23]) (by simp [s, algebraMapInProof_184])
  have g0Impl : ω.map φ * P = _ := g 0
  have g1 : (matrixInProof_158 c K a).map φ * P = _ := g 1
  generalize d 0 = μ, d 1 = α at g0Impl g1
  choose p hp using fun i => oneLtLog (μ i) (α i) _ (inlNeZero e i) ((scalarColumnImageEqToReal _ _ _).1 g0Impl i)
    (eval_map_algebraMap f (α i) ▸ (aevalIffEval_3 e g1).1 (by rw [← aevalIdentity_47, z, Matrix.map_zero _ (map_zero _)]) i)
  have it := Algebra.IsIntegral.isIntegral (R := K) (A := k)
  obtain ⟨l, hl⟩ := lam fun i => p i %ₘ minpoly K (μ i)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun i => l (p i %ₘ minpoly K (μ i))
  choose n hn using hb
  replace hn : ∀ i, (n i : k) = ((b.1 • l (p i %ₘ minpoly K (μ i)) : ℚ) : k) := fun i => by rw [← hn]; simp
  obtain ⟨y, hy⟩ := h.matrixMembership e (d := fun i => (n i : k)) fun i a' b' q => by
    have e1 : μ a' = μ b' := by simpa using existsNeZeroInjective e g0Impl (u := 1) (v := 0) (by simp [valuationBound_23]) q
    have e2 : μ a' = μ i := by
      simpa using existsNeZeroInjective e g0Impl (u := 0) (v := μ i) (by rw [← h.depIdentity_8 valuationBound_23, (scalarColumnImageEqToReal _ _ _).1 g0Impl, matrixIdentity_243, map_smul]; simp [matrixIdentity_243]) q
    have e3Impl := existsNeZeroInjective e g1 (u := 1) (v := α i) (by
      rw [one_smul, ← sub_eq_iff_eq_add', algebraMapIdentity_2, ← h.colIdentity, ← algebraMapIdentity_2, (scalarColumnImageEqToReal _ _ _).1 g1, matrixIdentity_243, map_smul]; rfl) q
    rw [hn, hn, hn, ← Rat.cast_add, ← smul_add, ← l.map_add, ← e1, ← e2, ← add_modByMonic,
      minpolyIdentity (it _) (q := p i + p b') (by rw [map_add, hp, e3Impl, one_mul, add_comm, ← hp, ← hp, ← e1, ← e2])]
  have t : ∀ τ : k ≃ₐ[K] k, τ ∘ y = y := fun τ => sub_eq_zero.1 (h.inj _ (by
    let ψ : k →+* k := τ
    have u : ∀ {M : Matrix ι ι k} {d} (_ : M * P = P * diagonal d) i, M.map ψ *ᵥ (P.map ψ)ᵀ i = ψ (d i) • (P.map ψ)ᵀ i := fun r i =>
      (mapMatrixIdentity_7 ψ _ (Pᵀ i)).symm.trans (by rw [(scalarColumnImageEqToReal _ _ _).1 r]; ext; simp)
    have w : ∀ M : Matrix ι ι K, (M.map φ).map ψ = M.map φ := fun M => Matrix.ext fun _ _ => τ.commutes _
    rw [matrixIdentity_243, map_sub, sub_eq_zero]
    refine aEqB_38 (P := P.map ψ) (P' := P'.map ψ) (by rw [← Matrix.map_mul, e]; simp) fun i =>
      (algebraMapIdentity_2 ψ y ▸ u hy i).trans (optionEquivLeftCoeff e hy fun j q => ?_).symm
    have e1 := co e g0Impl (w ω ▸ u g0Impl i) q
    have e2 := co e g1 (w _ ▸ u g1 i) q
    rw [map_intCast, hn, hn, minpolyIdentity (it _) (q := p i) (by rw [hp, e1, e2, ← hp]; exact (aeval_algHom_apply τ _ _).symm), e1]
    exact congrArg (fun m => ((b.1 • l (p i %ₘ m) : ℚ) : k)) (minpoly.algEquiv_eq τ _)))
  choose x hx using fun i => IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (y i)).2 fun τ => congrFun (t τ) i)
  obtain rfl : φ ∘ x = y := funext hx
  rw [← algebraMapIdentity_2] at hy
  have q : ∀ i, α i = 0 ↔ (n i : k) = 0 := fun i => by
    rw [hn, Rat.cast_eq_zero, smul_eq_zero_iff_right (nonZeroDivisors.coe_ne_zero b)]
    refine ⟨fun r => by rw [minpolyIdentity (it _) (q := 0) (by rw [hp, r, map_zero]), zero_modByMonic, map_zero], fun r => by_contra fun w =>
      hl i (fun m m0 => smul_ne_zero m0.ne' fun u => w ?_) r⟩
    rw [← hp, ← aeval_modByMonic_eq_self_of_root (minpoly.aeval K (μ i)), u, map_zero]
  refine ⟨x, ⟨Finset.univ.image n, Matrix.map_injective φ.injective ?_⟩, fun v => ⟨fun r => (totalDegreeIffEval φ).1 (valueEqZero_204 e g1 hy (fun i => (q i).1)
    ((totalDegreeIffEval φ).2 r)), fun r => (totalDegreeIffEval φ).1 (valueEqZero_204 e hy g1 (fun i => (q i).2) ((totalDegreeIffEval φ).2 r))⟩⟩
  beta_reduce
  rw [← aeval_map_algebraMap K (matrixInProof_158 c K x), aevalIdentity_47, Matrix.map_zero _ (map_zero φ)]
  refine (aevalIffEval_3 e hy).2 fun i => ?_
  simp only [Polynomial.map_prod, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_image_of_mem n (Finset.mem_univ i)) (by simp)

end PureShimura.NumberFieldLamCondition
