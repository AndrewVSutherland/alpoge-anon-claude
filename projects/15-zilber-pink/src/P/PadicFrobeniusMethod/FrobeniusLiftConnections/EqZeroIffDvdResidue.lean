import P.PadicFrobeniusMethod.FrobeniusLiftConnections.InjectiveEqSum

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusLifts
open Matrix Polynomial IsLocalRing
variable {R B A A' : Type} [CommRing R] [CommRing B] [CommRing A] [CommRing A'] {p r : ℕ} {V : ValuationSubring ℂ}

def natDegreeNeEval_2 : (Fin r → A) →ₗ[A] A[X] := Fintype.linearCombination A fun l => X ^ l.1
theorem mulIdentity_99 (a : Fin r → A) : natDegreeNeEval_2 a = ∑ l, C (a l) * X ^ l.1 := by simp [natDegreeNeEval_2, Fintype.linearCombination_apply, smul_eq_C_mul]
theorem coeffIdentity_341 (a : Fin r → A) (l : Fin r) : (natDegreeNeEval_2 a).coeff l = a l := by simp [mulIdentity_99, coeff_X_pow, Fin.val_inj]
theorem mulIdentityPolynomialEq (f : A →+* A') (a : Fin r → A) : (natDegreeNeEval_2 a).map f = natDegreeNeEval_2 (f ∘ a) := by simp [mulIdentity_99, Polynomial.map_sum]
abbrev prodEqMul (f : A →+* A') : A[X][X] →+* A'[X][X] := mapRingHom (mapRingHom f)
theorem aevalIdentity_11 (f : A →+* A') (D : A[X][X]) (a : Fin r → A) : (prodEqMul f D).eval (natDegreeNeEval_2 (f ∘ a)) = (D.eval (natDegreeNeEval_2 a)).map f :=
  mulIdentityPolynomialEq f a ▸ (eval_map _ _).trans (eval₂_at_apply (mapRingHom f) _)
theorem derivativeIdentity_4 (f : A →+* A') (D : A[X][X]) (a : Fin r → A) :
    (prodEqMul f D).derivative.eval (natDegreeNeEval_2 (f ∘ a)) = (D.derivative.eval (natDegreeNeEval_2 a)).map f := (congrArg _ (derivative_map _ _)).trans (aevalIdentity_11 f _ a)
def matrixInProof_25 (r : ℕ) (Q : A[X]) (μ : ℕ) : Matrix (Fin r) (Fin r) A := of fun j l => (Q * X ^ l.1).coeff (μ + j)
theorem matrixIdentity_1240 (f : A →+* A') (Q : A[X]) (μ : ℕ) : f (matrixInProof_25 r Q μ).det = (matrixInProof_25 r (Q.map f) μ).det :=
  (f.map_det _).trans (congrArg det (Matrix.ext fun j l => by simp [matrixInProof_25, ← coeff_map]))
theorem matrixNeZero_93 [IsDomain A] {Q : A[X]} (q : Q ≠ 0) : (matrixInProof_25 r Q Q.natDegree).det ≠ 0 := by
  rw [det_of_upperTriangular (M := matrixInProof_25 r Q Q.natDegree) fun j l (c : l < j) => coeff_eq_zero_of_natDegree_lt (by rw [natDegree_mul_X_pow _ q]; omega)]
  exact Finset.prod_ne_zero_iff.2 fun j _ => by simpa [matrixInProof_25] using q
theorem evalMemMul (D : A[X][X]) {I J : Ideal A} (l : J ≤ I) {u₀ u z : Fin r → A} (a : ∀ i, (u - u₀) i ∈ I) (b : ∀ i, z i ∈ J) (μ : ℕ)
    (j : Fin r) : (D.eval (natDegreeNeEval_2 (u + z))).coeff (μ + j) - (D.eval (natDegreeNeEval_2 u)).coeff (μ + j) -
      (matrixInProof_25 r (D.derivative.eval (natDegreeNeEval_2 u₀)) μ *ᵥ z) j ∈ J * I := by
  have m : ∀ (I : Ideal A) (a : Fin r → A), (∀ i, a i ∈ I) → natDegreeNeEval_2 a ∈ I.map C := fun I a t =>
    mulIdentity_99 a ▸ sum_mem fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (t i))
  obtain ⟨k, e⟩ := D.binomExpansion (natDegreeNeEval_2 u) (natDegreeNeEval_2 z)
  obtain ⟨k', e'⟩ := D.derivative.evalSubFactor (natDegreeNeEval_2 u) (natDegreeNeEval_2 u₀)
  rw [show (matrixInProof_25 r (D.derivative.eval (natDegreeNeEval_2 u₀)) μ *ᵥ z) j = (D.derivative.eval (natDegreeNeEval_2 u₀) * natDegreeNeEval_2 z).coeff (μ + j) by
    simp [matrixInProof_25, mulVec, dotProduct, mulIdentity_99 z, Finset.mul_sum, mul_left_comm _ (C _), mul_comm (z _)], ← coeff_sub, ← coeff_sub,
    map_add natDegreeNeEval_2, show D.eval (natDegreeNeEval_2 u + natDegreeNeEval_2 z) - D.eval (natDegreeNeEval_2 u) - D.derivative.eval (natDegreeNeEval_2 u₀) * natDegreeNeEval_2 z =
      natDegreeNeEval_2 z * (k' * natDegreeNeEval_2 (u - u₀) + k * natDegreeNeEval_2 z) by rw [map_sub]; linear_combination e + natDegreeNeEval_2 z * e']
  exact Ideal.mem_map_C_iff.1 (Ideal.map_mul C J I ▸ Ideal.mul_mem_mul (m _ _ b) (add_mem (Ideal.mul_mem_left _ _ (m _ _ a))
    (Ideal.mul_mem_left _ _ (m _ _ fun i => l (b i))))) _
variable (i : Fin r)
def Dt (φ : R →+* A) (u : A[X]) : MvPolynomial (Option (Fin r)) R →+* A[X][X] := MvPolynomial.eval₂Hom (C.comp (C.comp φ))
  fun q => q.elim X fun l => C ((if l = i then u else 0) - X ^ l.1)
theorem dFunLikeCongrFunEq (f : A →+* A') (φ : R →+* A) (u : A[X]) (Δ) : prodEqMul f (Dt i φ u Δ) = Dt i (f.comp φ) (u.map f) Δ :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (prodEqMul f).comp (Dt i φ u)) (by simp [Dt]) fun q => by
    cases q <;> simp [Dt, apply_ite (Polynomial.map f), -map_sub]) Δ
theorem prodIdentity_112 {K : Type} [Fintype K] {x : R →+* A} {Δ c} {a : K → Option (Fin r) → A} (u : A[X])
    (h : MvPolynomial.map x Δ = ∏ k, .C c * ∑ q, .C (a k q) * .X q) :
    Dt i x u Δ = ∏ k, C (C c) * (C (C (a k none)) * X + C (C (a k i) * u - natDegreeNeEval_2 fun l => a k (some l))) := by
  rw [show Dt i x u Δ = Dt i (.id A) u (Δ.map x) from
    (MvPolynomial.eval₂_map x _ (C.comp (C.comp (.id A))) Δ).symm, h]
  simp [Dt, mulIdentity_99, mul_sub, apply_ite C]
variable (ι : R →+* B) (g : Fin r → B) (F₀ : Fin r → R)
def SubringAlgebraMapCondition (x' : B →+* V) : Prop := x' (g i) ≠ 0 ∧ ∀ j, ∃ F, x' (g j) = x' (g i) * F ∧ ¬ IsUnit (F - x' (ι (F₀ j)))
variable {i ι g F₀}
theorem mvPolynomialEqAeval {K : Type} [Fintype K] {z : K → B →+* V} {x : R →+* V} {c : V} (c0 : c ≠ 0) (z1Impl : Function.Injective z)
    (z2Impl : ∀ x' : B →+* V, x'.comp ι = x ↔ ∃ k, z k = x') {Δ : B → MvPolynomial (Option (Fin r)) R} (powMemAddSubmonoid : ∀ β,
      MvPolynomial.map x (Δ β) = ∏ k, .C c * ∑ q : Option (Fin r), .C (z k (q.elim (g i * β) g)) * .X q)
    (n : ∀ x' : B →+* V, ∃ j, x' (g j) ≠ 0) (u : ∃! x' : B →+* V, x'.comp ι = x ∧ SubringAlgebraMapCondition i ι g F₀ x') :
    ∃ (x' : B →+* V) (F : Fin r → V) (P : V[X][X]) (γ : V), x'.comp ι = x ∧ SubringAlgebraMapCondition i ι g F₀ x' ∧ (∀ j, x' (g j) = x' (g i) * F j) ∧
      residue V ∘ F = residue V ∘ x ∘ F₀ ∧ γ ≠ 0 ∧ (P.eval (natDegreeNeEval_2 F)).map (residue V) ≠ 0 ∧
      Dt i x 0 (Δ 1) = C (C γ) * ((X - C (natDegreeNeEval_2 F)) * P) ∧ ∀ β, (Dt i x (natDegreeNeEval_2 F) (Δ β)).coeff 1 = C (γ * x' β) * P.eval (natDegreeNeEval_2 F) := by
  classical
  obtain ⟨x', ⟨a1, a2⟩, a3⟩ := u
  obtain ⟨k₀, rfl⟩ := (z2Impl _).1 a1
  choose F f1 f2 using a2.2
  have f3Impl : ∀ j, residue V (F j) = residue V (x (F₀ j)) := fun j => a1 ▸ Ideal.Quotient.eq.2 (f2 j)
  have : ∀ k, ∃ (γ : V) (a : Fin r → V), γ ≠ 0 ∧ (∀ l, z k (g l) = γ * a l) ∧
      (k ≠ k₀ → (C (a i) * natDegreeNeEval_2 F - natDegreeNeEval_2 a).map (residue V) ≠ 0) := fun k => by
    have : Nonempty (Fin r) := ⟨i⟩
    obtain ⟨j, hj⟩ := Finite.exists_max fun l => V.valuation (z k (g l))
    choose a ha using fun l => (V.valuation_le_iff _ _).1 (hj l)
    replace ha : ∀ l, z k (g l) = z k (g j) * a l := fun l => Subtype.ext ((ha l).symm.trans (mul_comm _ _))
    have j0Impl : z k (g j) ≠ 0 := fun e => (n (z k)).elim fun l t => t (by rw [ha, e, zero_mul])
    refine ⟨_, a, j0Impl, ha, fun t e => t (z1Impl (a3 _ ⟨(z2Impl _).2 ⟨k, rfl⟩, ?_⟩))⟩
    replace e : ∀ l, residue V (a i) * residue V (F l) = residue V (a l) := fun l => by
      simpa [coeffIdentity_341, sub_eq_zero] using congrArg (coeff · l) e
    obtain ⟨w, hw⟩ := (residue_ne_zero_iff_isUnit (a i)).1 (left_ne_zero_of_mul_eq_one ((e j).trans (by
      rw [← mul_left_cancel₀ j0Impl ((mul_one _).trans (ha j)), map_one])))
    refine ⟨ha i ▸ mul_ne_zero j0Impl (hw ▸ w.ne_zero), fun l => ⟨w⁻¹.1 * a l, by
      rw [ha i, ← hw, mul_assoc, w.mul_inv_cancel_left, ← ha], (residue_eq_zero_iff _).1 ?_⟩⟩
    rw [map_sub, map_mul, ← e, ← hw, ← mul_assoc, ← map_mul, w.inv_mul, map_one, one_mul, f3Impl, ← (z2Impl _).2 ⟨k, rfl⟩]
    exact sub_self _
  choose γ a b1Impl b2Impl b3Impl using this
  have p1 : ∀ k, (natDegreeNeEval_2 fun l => z k (g l)) = C (γ k) * natDegreeNeEval_2 (a k) := fun k => by
    rw [← smul_eq_C_mul, ← map_smul]; exact congrArg natDegreeNeEval_2 (funext (b2Impl k))
  have p2 : (natDegreeNeEval_2 fun l => z k₀ (g l)) = C (z k₀ (g i)) * natDegreeNeEval_2 F := by rw [← smul_eq_C_mul, ← map_smul]; exact congrArg natDegreeNeEval_2 (funext f1)
  refine ⟨_, F, ∏ k ∈ Finset.univ.erase k₀, (C (C (a k i)) * X - C (natDegreeNeEval_2 (a k))), c * z k₀ (g i) * ∏ k ∈ Finset.univ.erase k₀, c * γ k,
    a1, a2, f1, funext f3Impl, mul_ne_zero (mul_ne_zero c0 a2.1) (Finset.prod_ne_zero_iff.2 fun k _ => mul_ne_zero c0 (b1Impl k)), ?_, ?_,
    fun β => ?_⟩
  · rw [eval_prod, Polynomial.map_prod]
    exact Finset.prod_ne_zero_iff.2 fun k t => by simpa only [eval_sub, eval_mul, eval_C, eval_X] using b3Impl k (Finset.ne_of_mem_erase t)
  · rw [prodIdentity_112 i 0 (powMemAddSubmonoid 1), ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀), map_mul, map_mul, map_prod, map_prod,
      mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    simp only [Option.elim, mul_one, mul_zero, zero_sub]
    exact congrArg₂ _ (by rw [p2]; simp only [map_mul, map_neg]; ring) (Finset.prod_congr rfl fun k _ => by
      rw [p1, b2Impl]; simp only [map_mul, map_neg]; ring)
  · rw [prodIdentity_112 i _ (powMemAddSubmonoid β), ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
    simp only [Option.elim]
    rw [p2, sub_self, map_zero, add_zero, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_zero_eq_eval_zero,
      eval_prod, eval_prod, mul_right_comm _ _ (z k₀ β), map_mul C, map_prod, mul_assoc (C _), ← Finset.prod_mul_distrib,
      ← mul_assoc, ← map_mul, map_mul (z k₀), ← mul_assoc]
    exact congrArg _ (Finset.prod_congr rfl fun k _ => by
      simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, p1, b2Impl k i, map_mul]; ring)
theorem submoduleEqM [IsLocalRing A] (D : A[X][X]) {u F F' : Fin r → A} {μ : ℕ} (d : IsUnit (matrixInProof_25 r (D.derivative.eval (natDegreeNeEval_2 u)) μ).det)
    (a : residue A ∘ F = residue A ∘ u) (a' : residue A ∘ F' = residue A ∘ u) (b : D.eval (natDegreeNeEval_2 F) = 0)
    (b' : ∀ j : Fin r, (D.eval (natDegreeNeEval_2 F')).coeff (μ + j) = 0) : F' = F := by
  have l : Ideal.span (Set.range (F' - F)) ≤ maximalIdeal A :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Ideal.Quotient.eq.1 (congrFun (a'.trans a.symm) j))
  have e := evalMemMul D l (fun j => Ideal.Quotient.eq.1 (congrFun a j)) (fun j => Ideal.subset_span ⟨j, rfl⟩) μ
  simp only [add_sub_cancel, b, b', coeff_zero, sub_self, zero_sub, neg_mem_iff, mul_comm _ (maximalIdeal A)] at e
  refine sub_eq_zero.1 (funext fun j => (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (Submodule.fg_span
    (Set.finite_range (F' - F))) (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ?_)) (maximalIdeal_le_jacobson _)).le
      (Ideal.subset_span ⟨j, rfl⟩))
  rw [show (F' - F) j = ((matrixInProof_25 r (D.derivative.eval (natDegreeNeEval_2 u)) μ)⁻¹ *ᵥ matrixInProof_25 r (D.derivative.eval (natDegreeNeEval_2 u)) μ *ᵥ (F' - F)) j by
    rw [mulVec_mulVec, nonsing_inv_mul _ d, one_mulVec], mulVec, dotProduct]
  exact sum_mem fun k _ => Ideal.mul_mem_left _ _ (e k)
theorem totalDegreeEqAeval_2 {Y : (A →+* V) → Prop} (pV : ¬ IsUnit (p : V)) (p0 : (p : V) ≠ 0) (d : ∀ f, ¬ (p : A) ∣ f → ∃ y, Y y ∧ IsUnit (y f))
    (a : ℕ) (f : A) (h : ∀ y, Y y → (p : V) ^ a ∣ y f) : (p : A) ^ a ∣ f := by
  induction a generalizing f with
  | zero => simp
  | succ a ih =>
    obtain ⟨f, rfl⟩ : (p : A) ∣ f := by_contra fun c => (d f c).elim fun y t =>
      pV (isUnit_of_dvd_unit ((dvd_pow_self _ a.succ_ne_zero).trans (h y t.1)) t.2)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih f fun y t => (mul_dvd_mul_iff_left p0).1 (by simpa only [pow_succ', map_mul, map_natCast] using h y t))
theorem rangeMembership_2 {𝒳 : Set (R →+* V)} (hp : p.Prime) (coeffIffRange : IsRegular (p : R)) [IsHausdorff (Ideal.span {(p : R)}) R] (P : Prime (p : R))
    (pV : ¬ IsUnit (p : V)) (singleMembership : ι.Finite) (etaleLam : (Localization.awayMap ι p).Etale) (n : ∀ x' : B →+* V, ∃ j, x' (g j) ≠ 0)
    (d : ∀ f, ¬ (p : R) ∣ f → ∃ x ∈ 𝒳, IsUnit (x f)) (u : ∀ x ∈ 𝒳, ∃! x' : B →+* V, x'.comp ι = x ∧ SubringAlgebraMapCondition i ι g F₀ x') :
    ∃ h, ¬ (p : R) ∣ h ∧ ∀ (S : Type) [CommRing S] (η : R →+* S), IsRegular (p : S) ∧ IsAdicComplete (Ideal.span {(p : S)}) S →
    IsUnit (η h) → (∀ f, ¬ (p : S) ∣ f → ∃ y : S →+* V, y.comp η ∈ 𝒳 ∧ IsUnit (y f)) →
    ∃ (s : B →+* S) (F : Fin r → S), s.comp ι = η ∧ (∀ j, s (g j) = s (g i) * F j ∧ (p : S) ∣ F j - η (F₀ j)) ∧
      (∀ y : S →+* V, y.comp η ∈ 𝒳 → SubringAlgebraMapCondition i ι g F₀ (y.comp s)) ∧ ∃ v ∈ η.range ⊔ Subring.closure (Set.range F), IsRegular v ∧
        ∀ β, v * s β ∈ η.range ⊔ Subring.closure (Set.range F) := by
  have := dominatesComap P coeffIffRange
  have p0 : (p : V) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have nd : ∀ {a b : R}, ¬ (p : R) ∣ a → ¬ (p : R) ∣ b → ¬ (p : R) ∣ a * b := fun a b c => (P.dvd_or_dvd c).elim a b
  obtain ⟨h₀, h0, wittVectorSubfield_16, hΔ⟩ := injectiveEqSum (κ := Option (Fin r)) (V := V) ι hp.ne_zero singleMembership etaleLam
  obtain ⟨k, h₁, rfl, h1⟩ := (rEqPow (π := (p : R))).2 h₀ h0
  obtain ⟨Δ, hEvalEqAeval⟩ : ∃ Δ : B → _, ∀ β, Δ β = wittVectorSubfield_16 fun q => q.elim (g i * β) g := ⟨_, fun _ => rfl⟩
  have PT := fun (x : R →+* V) m (t : IsUnit (x h₁)) => have c : x (p ^ k * h₁) ≠ 0 := by simp [p0, t.ne_zero]
    (hΔ x c).elim fun _ a => a.elim fun _ a => a.elim fun z a => mvPolynomialEqAeval c a.1 a.2.1 (Δ := Δ) (fun β => hEvalEqAeval β ▸ a.2.2 _) n (u x m)
  have explicitBounds_10 : ∀ x : R →+* V, prodEqMul x (Dt i (.id R) 0 (Δ 1)) = Dt i x 0 (Δ 1) := fun x => by rw [dFunLikeCongrFunEq, Polynomial.map_zero]; rfl
  obtain ⟨a, D, e, d0⟩ : ∃ a D, Dt i (.id R) 0 (Δ 1) = C (C (p : R)) ^ a * D ∧ ¬ C (C (p : R)) ∣ D :=
    ⟨_, (FiniteMultiplicity.not_iff_forall.not_right.2 fun c => by
      obtain ⟨x, m, t⟩ := d h₁ h1
      obtain ⟨-, F, W, γ, -, -, -, -, g0Impl, finsuppStrictBound, e, -⟩ := PT x m t
      simp only [← map_pow, C_dvd_iff_dvd_coeff] at c
      rw [← explicitBounds_10, show Dt i (.id R) 0 (Δ 1) = 0 from ext fun a => ext fun b => rEqPow.1 _ fun k => c k a b, map_zero] at e
      exact mul_ne_zero (by simpa) (mul_ne_zero (X_sub_C_ne_zero _) fun o => finsuppStrictBound (by simp [o])) e.symm).exists_eq_pow_mul_and_not_dvd⟩
  simp only [C_dvd_iff_dvd_coeff, not_forall] at d0
  obtain ⟨a1, a2, d0⟩ := d0
  have PT : ∀ x ∈ 𝒳, IsUnit (x h₁) → ∃ (x' : B →+* V) (F : Fin r → V), x'.comp ι = x ∧ SubringAlgebraMapCondition i ι g F₀ x' ∧
      (∀ j, x' (g j) = x' (g i) * F j) ∧ residue V ∘ F = residue V ∘ x ∘ F₀ ∧ (prodEqMul x D).eval (natDegreeNeEval_2 F) = 0 ∧
      (IsUnit (x ((D.coeff a1).coeff a2)) → ((prodEqMul x D).derivative.eval (natDegreeNeEval_2 F)).map (residue V) ≠ 0) ∧
      ∀ β, (Dt i x (natDegreeNeEval_2 F) (Δ β)).coeff 1 = C (p ^ a * x' β) * (prodEqMul x D).derivative.eval (natDegreeNeEval_2 F) := fun x m t => by
    obtain ⟨x', F, W, γ, b1Impl, b2Impl, b3Impl, b4Impl, g0Impl, finsuppStrictBound, o, pointSubmoduleLePow⟩ := PT x m t
    rw [← explicitBounds_10, e, map_mul, show prodEqMul x (C (C (p : R)) ^ a) = C (C ((p : V) ^ a)) by simp] at o
    have oneMemPow := congrArg (fun E => E.derivative.eval (natDegreeNeEval_2 F)) o
    simp only [derivative_mul, derivative_C, derivative_sub, derivative_X, zero_mul, zero_add, sub_zero, one_mul, eval_mul,
      eval_add, eval_C, eval_sub, eval_X, sub_self, add_zero] at oneMemPow
    refine ⟨x', F, b1Impl, b2Impl, b3Impl, b4Impl, (mul_eq_zero_iff_left (C_ne_zero.2 (pow_ne_zero a p0))).1 (by
      simpa only [eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, mul_zero] using congrArg (eval (natDegreeNeEval_2 F)) o),
      fun c z => finsuppStrictBound ?_, fun β => by rw [pointSubmoduleLePow, map_mul, map_mul, mul_right_comm, ← oneMemPow, mul_right_comm]⟩
    obtain ⟨w, hw⟩ : γ ∣ p ^ a := c.dvd_mul_right.1 ⟨_, by
      simpa only [coeff_C_mul, coe_mapRingHom, coeff_map] using congrArg (fun E => (E.coeff a1).coeff a2) o⟩
    rw [hw, map_mul, mul_assoc] at oneMemPow
    rw [← mul_left_cancel₀ (C_ne_zero.2 g0Impl) oneMemPow, Polynomial.map_mul, z, mul_zero]
  have := (Ideal.span_singleton_prime P.1).2 P
  have q0 : (D.derivative.eval (natDegreeNeEval_2 F₀)).map (Ideal.Quotient.mk (.span {(p : R)})) ≠ 0 := fun c => by
    obtain ⟨x, m, t⟩ := d _ (nd h1 d0)
    rw [map_mul, IsUnit.mul_iff] at t
    obtain ⟨-, F, -, -, -, b, -, o, -⟩ := PT x m t.1
    refine o t.2 (ext fun j => ?_)
    obtain ⟨w, hw⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 ((coeff_map _ j).symm.trans (congrArg (coeff · j) c))
    rw [← derivativeIdentity_4, b, derivativeIdentity_4, derivativeIdentity_4, coeff_map, coeff_map, hw, map_mul, map_mul, map_natCast x, (residue_eq_zero_iff _).2 pV,
      zero_mul, coeff_zero]
  have subalgebraInProof_4 : ∀ j, (p : R) ∣ (D.eval (natDegreeNeEval_2 F₀)).coeff j := fun j => by_contra fun c => by
    obtain ⟨x, m, t⟩ := d _ (nd h1 c)
    rw [map_mul, IsUnit.mul_iff] at t
    obtain ⟨-, F, -, -, -, b, o, -⟩ := PT x m t.1
    refine (residue_ne_zero_iff_isUnit _).2 t.2 ?_
    rw [← coeff_map, ← coeff_map, ← aevalIdentity_11, ← aevalIdentity_11, ← b, aevalIdentity_11, o]; simp
  have q1Impl := matrixNeZero_93 (r := r) q0
  rw [← leadingCoeff_ne_zero, leadingCoeff, coeff_map] at q0
  rw [← matrixIdentity_1240] at q1Impl
  generalize natDegree (R := R ⧸ Ideal.span {(p : R)}) _ = μ at q0 q1Impl
  refine ⟨_, nd h1 (nd (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).2 q1Impl) (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).2 q0)),
    fun S _ η ⟨submoduleInProof_2, _⟩ t morSubalgebraEndGt => ?_⟩
  rw [map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff, matrixIdentity_1240, ← coeff_map, ← derivativeIdentity_4] at t
  obtain ⟨w, ⟨w1Impl, w2Impl⟩, -⟩ := valueEqZero_568 (I := .span {(p : S)}) (fun w j => ((prodEqMul η D).eval (natDegreeNeEval_2 (η ∘ F₀ + w))).coeff (μ + j.1)) t.2.1
    (fun j => by rw [add_zero, aevalIdentity_11, coeff_map]; exact idealBound_13 η (Ideal.mem_span_singleton.2 (subalgebraInProof_4 _))) fun k v z b c j => by
      simpa only [add_assoc, ← pow_succ] using! evalMemMul (prodEqMul η D) (Ideal.pow_le_self k.succ_ne_zero) (u := η ∘ F₀ + v)
        (fun j => by simpa using b j) c μ j
  replace w1Impl : ∀ j, (η ∘ F₀ + w) j - η (F₀ j) ∈ Ideal.span {(p : S)} := by simpa using w1Impl
  generalize η ∘ F₀ + w = F at w1Impl w2Impl
  obtain ⟨v, hvImpl⟩ : IsUnit (((prodEqMul η D).derivative.eval (natDegreeNeEval_2 F)).coeff μ) := by
    simpa using isUnitInProof_6 t.2.2 (Ideal.Quotient.eq.1 (show Ideal.Quotient.mk (.span {(p : S)})
      (((prodEqMul η D).derivative.eval (natDegreeNeEval_2 F)).coeff μ) = Ideal.Quotient.mk _ (((prodEqMul η D).derivative.eval (natDegreeNeEval_2 (η ∘ F₀))).coeff μ) by
        rw [← coeff_map, ← coeff_map, ← derivativeIdentity_4, ← derivativeIdentity_4]; congr 3
        exact congrArg natDegreeNeEval_2 (_root_.funext fun j => Ideal.Quotient.eq.2 (w1Impl j))))
  have : ∀ y : S →+* V, y.comp η ∈ 𝒳 → ∃ x' : B →+* V, x'.comp ι = y.comp η ∧ SubringAlgebraMapCondition i ι g F₀ x' ∧ (∀ j, x' (g j) = x' (g i) * y (F j)) ∧
      ∀ β, y (((Dt i η (natDegreeNeEval_2 F) (Δ β)).coeff 1).coeff μ) = p ^ a * (x' β * y v) := fun y m => by
    obtain ⟨x', F', b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, -, phiInProof⟩ := PT _ m (t.1.map y)
    have c : prodEqMul (y.comp η) D = prodEqMul y (prodEqMul η D) := by simp [Polynomial.map_map, mapRingHom_comp]
    rw [c] at pointSubmoduleLePow phiInProof
    obtain rfl : y ∘ F = F' := submoduleEqM _ (u := y ∘ η ∘ F₀) (μ := μ) (by rw [derivativeIdentity_4, ← matrixIdentity_1240]; exact t.2.1.map y) b4Impl
      (funext fun j => Ideal.Quotient.eq.2 ((Ideal.span_singleton_le_iff_mem _).2 pV (map_sub y _ _ ▸ idealBound_13 y (w1Impl j)))) pointSubmoduleLePow
      fun j => by rw [aevalIdentity_11, coeff_map, congrFun w2Impl j]; exact map_zero y
    refine ⟨x', b1Impl, b2Impl, b3Impl, fun β => ?_⟩
    have := phiInProof β
    rw [derivativeIdentity_4, ← mulIdentityPolynomialEq, ← dFunLikeCongrFunEq, coe_mapRingHom (mapRingHom y), coeff_map, coe_mapRingHom y] at this
    rw [← coeff_map, this, coeff_C_mul, coeff_map, hvImpl, mul_assoc]
  choose x' c1 c2 c3Impl ofNatCond using this
  choose c hc using fun β => totalDegreeEqAeval_2 pV p0 morSubalgebraEndGt a _ fun y m => ⟨_, ofNatCond y m β⟩
  have spanUniv_3 : ∀ y m β, y (v⁻¹.1 * c β) = x' y m β := fun y m β => by
    have := ofNatCond y m β
    rw [hc, map_mul, map_pow, map_natCast] at this
    rw [map_mul, mul_left_cancel₀ (pow_ne_zero a p0) this, mul_left_comm, ← map_mul, v.inv_mul, map_one, mul_one]
  have ex : ∀ {f f' : S}, (∀ y : S →+* V, y.comp η ∈ 𝒳 → y f = y f') → f = f' := fun o => sub_eq_zero.1 (rEqPow.1 _ fun k =>
    totalDegreeEqAeval_2 pV p0 morSubalgebraEndGt k _ fun y m => by rw [map_sub, o y m, sub_self]; exact dvd_zero _)
  obtain ⟨s, hs⟩ : ∃ s : B →+* S, ∀ β, s β = v⁻¹.1 * c β := ⟨
    { toFun β := v⁻¹.1 * c β
      map_one' := ex fun y m => by rw [spanUniv_3 y m, map_one, map_one]
      map_mul' _ _ := ex fun y m => by rw [spanUniv_3 y m, map_mul (x' y m), map_mul y, spanUniv_3 y m, spanUniv_3 y m]
      map_zero' := ex fun y m => by rw [spanUniv_3 y m, map_zero, map_zero]
      map_add' _ _ := ex fun y m => by rw [spanUniv_3 y m, map_add (x' y m), map_add y, spanUniv_3 y m, spanUniv_3 y m] }, fun _ => rfl⟩
  simp only [← hs] at spanUniv_3
  have T : ∀ β, (p : S) ^ a * v.1 * s β ∈ η.range ⊔ Subring.closure (Set.range F) := fun β => by
    rw [hs, mul_assoc, v.mul_inv_cancel_left, ← hc]
    have := dFunLikeCongrFunEq i (Subring.subtype _) (η.codRestrict (η.range ⊔ Subring.closure (Set.range F)) fun z =>
      le_sup_left (a := η.range) ⟨z, rfl⟩) (natDegreeNeEval_2 fun j => ⟨F j, le_sup_right (a := η.range) (Subring.subset_closure ⟨j, rfl⟩)⟩) (Δ β)
    rw [mulIdentityPolynomialEq] at this
    rw [show Dt i η (natDegreeNeEval_2 F) (Δ β) = _ from this.symm, coe_mapRingHom, coeff_map, coe_mapRingHom, coeff_map]
    exact Subtype.prop _
  exact ⟨s, F, RingHom.ext fun z => ex fun y m => (spanUniv_3 y m _).trans (DFunLike.congr_fun (c1 y m) z), fun j => ⟨ex fun y m => by
    rw [map_mul, spanUniv_3 y m, spanUniv_3 y m, c3Impl], Ideal.mem_span_singleton.1 (w1Impl j)⟩, fun y m => (RingHom.ext (spanUniv_3 y m) : y.comp s = _) ▸ c2 y m,
    _, by simpa using T 1, (submoduleInProof_2.pow a).mul v.isRegular, T⟩

end PureShimura.FrobeniusLifts
