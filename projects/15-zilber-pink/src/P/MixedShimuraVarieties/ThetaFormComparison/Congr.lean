import P.MixedShimuraVarieties.MixedShimuraData.BijOnConnectedComponentIn

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.RankTransposeToCTheory
open Matrix Complex PureShimura SubmoduleFinAttributeCandData
open SiegelModularVarieties (idealMvPowerSeries_2 matrixSymplecticGroup Pt SubringIsHomogeneousOneData matrixInProof_36 matrixInProof_37)
open OptimalSubvarieties (analyticAtIdentity bkImpl subringInProof_9 subalgebraInProof_3 SubringSubalgebraCondition CharZeroSymplecticGroupCondition MorGtIsSymmCondition DetMatrixCondition e3Impl matrixInProof_12)

section
variable {A B V P Q : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A] [AddCommGroup B] [Module ℂ B]
  [FiniteDimensional ℂ B] [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
theorem linearMapIdentity_8 (f : A × B →ₗ[ℂ] A × B) (a : A →ₗ[ℂ] A) (h : ∀ x y, (f (x, y)).1 = a x) :
    LinearMap.det f = LinearMap.det a * LinearMap.det (LinearMap.snd ℂ A B ∘ₗ f ∘ₗ LinearMap.inr ℂ A B) := by
  let u := Module.finBasis ℂ A
  let w := Module.finBasis ℂ B
  rw [← LinearMap.det_toMatrix (u.prod w), ← LinearMap.det_toMatrix u, ← LinearMap.det_toMatrix w,
    ← det_fromBlocks_zero₁₂ _ (LinearMap.toMatrix u w (LinearMap.snd ℂ A B ∘ₗ f ∘ₗ LinearMap.inl ℂ A B))]
  congr 1
  ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply, h]
theorem linearMapIdentity_13 (hat : V →ₗ[ℂ] P) (N : V →ₗ[ℂ] A) (C : A →ₗ[ℂ] V) (o : Function.Surjective hat) (k : ∀ x, N x = 0 ↔ hat x = 0)
    (d : LinearMap.det (N ∘ₗ C) ≠ 0) : Nonempty (P ≃ₗ[ℂ] A) ∧ ∀ κ : P ≃ₗ[ℂ] A, ∃ c, ∀ Γ : V →ₗ[ℂ] V,
      LinearMap.det (N ∘ₗ Γ ∘ₗ C) = c * LinearMap.det (hat ∘ₗ Γ ∘ₗ C ∘ₗ κ.toLinearMap) := by
  have b : Function.Bijective (N ∘ₗ C) := (LinearMap.equivOfDetNeZero _ d).bijective
  have s : ∀ x, ∃ y, N (C y) = N x ∧ hat (C y) = hat x := fun x => (b.2 (N x)).imp fun y e =>
    ⟨e, sub_eq_zero.1 (by rw [← map_sub, ← k, map_sub]; exact sub_eq_zero.2 e)⟩
  let θ := LinearEquiv.ofBijective (hat ∘ₗ C) ⟨(injective_iff_map_eq_zero _).2 fun y e =>
    (injective_iff_map_eq_zero _).1 b.1 y ((k _).2 e), fun p => by
      obtain ⟨x, rfl⟩ := o p; exact (s x).imp fun _ h => h.2⟩
  refine ⟨⟨θ.symm⟩, fun κ => ⟨LinearMap.det (κ.symm.toLinearMap ∘ₗ N ∘ₗ C ∘ₗ θ.symm.toLinearMap), fun Γ => ?_⟩⟩
  rw [← LinearMap.det_conj _ κ.symm, ← LinearMap.det_comp]
  refine congrArg _ (LinearMap.ext fun p => ?_)
  obtain ⟨y, e1, e2⟩ := s (Γ (C (κ p)))
  change κ.symm (N (Γ (C (κ p)))) = κ.symm (N (C (θ.symm (hat (Γ (C (κ p)))))))
  rw [← e2, show hat (C y) = θ y from rfl, θ.symm_apply_apply, e1]
theorem cardEqAlgebraMap (f : V →ₗ[ℂ] P) (g : V →ₗ[ℂ] Q) (h : ∀ x, g x = 0 → f x = 0) : ∃ k : Q →ₗ[ℂ] P, ∀ x, f x = k (g x) := by
  obtain ⟨s, e⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  obtain ⟨p, e'⟩ := (LinearMap.range g).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨f ∘ₗ s ∘ₗ p, fun x => sub_eq_zero.1 ?_⟩
  have : p (g x) = g.rangeRestrict x := LinearMap.congr_fun e' (g.rangeRestrict x)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, this, ← map_sub]
  exact h _ (by rw [map_sub]; exact sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun e (g.rangeRestrict x))).symm)
end
section
variable {a b c κ : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
theorem matrixZModEqOne {K : Type} [Field K] {M : Matrix a b K} (h : M.rank = Fintype.card a) : ∃ R : Matrix b a K, M * R = 1 := by
  obtain ⟨s, e⟩ := (toLin' M).exists_rightInverse_of_surjective
    (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fintype_fun_eq_card K).symm))
  exact ⟨LinearMap.toMatrix' s, by rw [← LinearMap.toMatrix'_toLin' M, ← LinearMap.toMatrix'_comp, e, LinearMap.toMatrix'_id]⟩
def renameEqCoeff (q : ℕ) (M : Matrix a b ℂ) : (Fin q → b → ℂ) →ₗ[ℂ] Fin q → a → ℂ :=
  LinearMap.pi fun t => (toLin' M).comp (LinearMap.proj t)
theorem matrixLinearMapEq (q : ℕ) (M : Matrix a b ℂ) (x : Fin q → b → ℂ) (t : Fin q) : renameEqCoeff q M x t = M *ᵥ x t := rfl
theorem linearMapEqDet (q : ℕ) (M : Matrix a a ℂ) : LinearMap.det (renameEqCoeff q M) = M.det ^ q := by
  rw [renameEqCoeff, LinearMap.det_pi]; simp
theorem mulEqLinearMap [Fintype c] [DecidableEq c] (q : ℕ) (M : Matrix a b ℂ) (N : Matrix b c ℂ) : renameEqCoeff q (M * N) = renameEqCoeff q M ∘ₗ renameEqCoeff q N :=
  LinearMap.ext fun _ => funext fun _ => (mulVec_mulVec _ _ _).symm
end
section
variable {a b c κ : Type}
def submonoidInProof_3 (F : (κ → ℂ) → Matrix a b ℂ) : Prop := ∃ L : Matrix a b (MvPolynomial κ ℂ), ∀ x, L.map (MvPolynomial.eval x) = F x
variable {F F' : (κ → ℂ) → Matrix a b ℂ}
theorem submonoidInProof_3.existsNeZeroInjective (h : ∀ i j, ∃ p, ∀ x, MvPolynomial.eval x p = F x i j) : submonoidInProof_3 F := by
  choose p h using h; exact ⟨of p, fun x => Matrix.ext fun i j => h i j x⟩
theorem submonoidInProof_3.mvPolynomialIdentity_293 (h : submonoidInProof_3 F) (i : a) (j : b) : ∃ p, ∀ x, MvPolynomial.eval x p = F x i j :=
  h.elim fun L e => ⟨L i j, fun x => congrFun (congrFun (e x) i) j⟩
theorem submonoidInProof_3.k (A : Matrix a b ℂ) : submonoidInProof_3 fun _ : κ → ℂ => A := .existsNeZeroInjective fun i j => ⟨.C (A i j), fun _ => MvPolynomial.eval_C _⟩
theorem submonoidInProof_3.add (h : submonoidInProof_3 F) (h' : submonoidInProof_3 F') : submonoidInProof_3 fun x => F x + F' x :=
  h.elim fun L e => h'.elim fun L' e' => ⟨L + L', fun x => by rw [Matrix.map_add _ (map_add _), e, e']⟩
theorem submonoidInProof_3.mul [Fintype b] {F' : (κ → ℂ) → Matrix b c ℂ} (h : submonoidInProof_3 F) (h' : submonoidInProof_3 F') : submonoidInProof_3 fun x => F x * F' x :=
  h.elim fun L e => h'.elim fun L' e' => ⟨L * L', fun x => by rw [Matrix.map_mul, e, e']⟩
theorem submonoidInProof_3.congr (h : submonoidInProof_3 F) (e : ∀ x, F x = F' x) : submonoidInProof_3 F' := funext e ▸ h
theorem submonoidInProof_3.algebraicIndependentEqZero (h : submonoidInProof_3 F) : submonoidInProof_3 fun x => (F x)ᵀ := .existsNeZeroInjective fun i j => h.mvPolynomialIdentity_293 j i
theorem submonoidInProof_3.natDegreeNeEval [Fintype κ] [DecidableEq κ] (Φ : (κ → ℂ) →ₗ[ℂ] Matrix a b ℂ) : submonoidInProof_3 Φ := .existsNeZeroInjective fun i j =>
  ⟨∑ k, .X k * .C (Φ (Pi.single k 1) i j), fun x => by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp [Matrix.sum_apply]⟩
theorem mNePolynomial {P : Type} [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P] [Fintype κ] [DecidableEq κ]
    (Φ : (κ → ℂ) →ₗ[ℂ] P →ₗ[ℂ] P) : ∃ s, ∀ x, MvPolynomial.eval x s = LinearMap.det (Φ x) := by
  let u := Module.finBasis ℂ P
  obtain ⟨L, e⟩ := submonoidInProof_3.natDegreeNeEval ((LinearMap.toMatrix u u).toLinearMap ∘ₗ Φ)
  exact ⟨L.det, fun x => by rw [RingHom.map_det, ← LinearMap.det_toMatrix u]; exact congrArg _ (e x)⟩
end
section
variable {G g r : ℕ} {T T' : Pt G} {X Z : matrixSymplecticGroup G ℂ}
theorem matrixIdentity_295 (h : T.IsSymm) : matrixInProof_36 T = (matrixInProof_37 T)ᵀ * J (Fin G) ℂ := by
  rw [matrixInProof_36, matrixInProof_37, transpose_fromRows, J, fromCols_mul_fromBlocks, h.eq]; simp
theorem matrixIdentity_439 (h : T.IsSymm) (s : SubringIsHomogeneousOneData X) : matrixInProof_36 T * X = -((X * matrixInProof_37 T)ᵀ * J (Fin G) ℂ) := by
  rw [matrixIdentity_295 h, Matrix.mul_assoc, eq_neg_of_add_eq_zero_right s, transpose_mul, Matrix.mul_neg, Matrix.mul_assoc]
theorem connectedComponentInMembership (h : X * matrixInProof_37 T = I • matrixInProof_37 T) {z : idealMvPowerSeries_2 G → ℂ} (a : X *ᵥ z = -I • z) (b : matrixInProof_36 T *ᵥ z = 0) : z = 0 := by
  have e : z = matrixInProof_37 T *ᵥ (z ∘ Sum.inr) := by
    rw [matrixInProof_36, fromCols_mulVec, one_mulVec, neg_mulVec, add_neg_eq_zero] at b
    rw [matrixInProof_37, fromRows_mulVec, ← b, one_mulVec, Sum.elim_comp_inl_inr]
  have : X *ᵥ z = I • z := by rw [e, mulVec_mulVec, h, smul_mulVec]
  refine (smul_eq_zero.1 (show (2 * I) • z = 0 from ?_)).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
  rw [two_mul, add_smul, ← this, add_eq_zero_iff_eq_neg]; nth_rw 1 [a]; rw [this, neg_smul]
theorem matrixIdentity_1029 {γ : matrixSymplecticGroup G ℤ} (h : (SiegelModularVarieties.den γ T).det ≠ 0) :
    γ.map (Int.cast : ℤ → ℂ) * matrixInProof_37 T = matrixInProof_37 (SiegelModularVarieties.arithmeticActionImpl γ T) * SiegelModularVarieties.den γ T := by
  conv_lhs => rw [← fromBlocks_toBlocks (γ.map _), matrixInProof_37, fromBlocks_mul_fromRows]
  rw [matrixInProof_37, fromRows_mul, SiegelModularVarieties.arithmeticActionImpl, Matrix.mul_assoc, nonsing_inv_mul _ h.isUnit]
  simp [SiegelModularVarieties.den]
theorem symplecticGroupMembership_14 (γ : SiegelModularVarieties.submoduleAddSubmonoid G) : γ.1.map (Int.cast : ℤ → ℂ) ∈ symplecticGroup (Fin G) ℂ := by
  have := congrArg (Int.castRingHom ℂ).mapMatrix (SymplecticGroup.mem_iff'.1 γ.2)
  rw [map_mul, map_mul] at this
  rw [SymplecticGroup.mem_iff', ← Matrix.map_J _ (Int.castRingHom ℂ)]; exact this
theorem fromRowsEqOne (γ : SiegelModularVarieties.submoduleAddSubmonoid G) (h : (SiegelModularVarieties.den γ.1 T).det ≠ 0) (s : T.IsSymm) (s' : (SiegelModularVarieties.arithmeticActionImpl γ.1 T).IsSymm) :
    (matrixInProof_36 (SiegelModularVarieties.arithmeticActionImpl γ.1 T) * γ.1.map (Int.cast : ℤ → ℂ) * fromRows (1 : Pt G) (0 : Pt G)).det * (SiegelModularVarieties.den γ.1 T).det = 1 := by
  rw [mul_comm, ← det_transpose (SiegelModularVarieties.den _ _), ← det_mul, matrixIdentity_295 s', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← transpose_mul, ← matrixIdentity_1029 h, transpose_mul, Matrix.mul_assoc (matrixInProof_37 T)ᵀ, Matrix.mul_assoc (matrixInProof_37 T)ᵀ,
    SymplecticGroup.mem_iff'.1 (symplecticGroupMembership_14 γ), ← matrixIdentity_295 s, matrixInProof_36, fromCols_mul_fromRows]
  simp
theorem mapMatrixIdentity_5 {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] (f : R →+* R') {A : matrixSymplecticGroup G R} (h : SubringIsHomogeneousOneData A) :
    SubringIsHomogeneousOneData (A.map f) := by
  have := congrArg f.mapMatrix h
  rw [map_add, map_mul, map_mul, map_zero] at this
  rw [SubringIsHomogeneousOneData, ← Matrix.map_J _ f]; exact this
theorem spanIdentity_13 : SubringIsHomogeneousOneData (0 : matrixSymplecticGroup G ℂ) := by simp [SubringIsHomogeneousOneData]
variable (c : ℂ) (a : matrixSymplecticGroup g ℂ) (v : subringInProof_9 g r ℂ) (S : subalgebraInProof_3 r ℂ) (T : Pt (g + r))
theorem inlIdentity_18 (i : idealMvPowerSeries_2 g) (j : Fin r) : analyticAtIdentity c a v S (e3Impl g r (.inl i)) (e3Impl g r (.inr (.inr j))) = v i j := by simp [analyticAtIdentity, OptimalSubvarieties.detEqFromCols]
theorem subringEqZero_3 : analyticAtIdentity 0 0 (0 : subringInProof_9 g r ℂ) 0 = 0 := by simp [analyticAtIdentity, OptimalSubvarieties.detEqFromCols]
theorem mulIdentity_239 (M : SubringSubalgebraCondition) (t : ℂ) : t • analyticAtIdentity c a v S = analyticAtIdentity (t * c) (t • a) (t • v) (t • S) := by
  simpa only [subringEqZero_3, zero_add] using ((M g r).1 ℂ 0 c t 0 a 0 v 0 S).1
theorem addIdentity_262 (M : SubringSubalgebraCondition) (c' : ℂ) (a' : matrixSymplecticGroup g ℂ) (v' : subringInProof_9 g r ℂ) (S' : subalgebraInProof_3 r ℂ) :
    analyticAtIdentity c a v S + analyticAtIdentity c' a' v' S' = analyticAtIdentity (c + c') (a + a') (v + v') (S + S') := by
  simpa only [one_smul, one_mul] using ((M g r).1 ℂ c c' 1 a a' v v' S S').1
theorem castAddNeNatAdd_2 (i : Fin g) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd g j := fun h => by
  have := congrArg Fin.val h; simp at this; omega
theorem matrixIdentity_440 (i : Fin g) (j : Fin r) :
    (matrixInProof_36 T * analyticAtIdentity 0 0 v S * matrixInProof_37 T) (Fin.castAdd r i) (Fin.natAdd g j) = (matrixInProof_36 (OptimalSubvarieties.rankLeMinpoly T) * v) i j := by
  simp [mul_apply, ← (e3Impl g r).sum_comp, analyticAtIdentity, OptimalSubvarieties.detEqFromCols]
  simp [e3Impl, matrixInProof_36, matrixInProof_37, one_apply, OptimalSubvarieties.rankLeMinpoly, castAddNeNatAdd_2]
theorem matrixIdentity_537 (i j : Fin r) : (matrixInProof_36 T * analyticAtIdentity 0 0 (0 : subringInProof_9 g r ℂ) S * matrixInProof_37 T) (Fin.natAdd g i) (Fin.natAdd g j) = S i j := by
  simp [mul_apply, ← (e3Impl g r).sum_comp, analyticAtIdentity, OptimalSubvarieties.detEqFromCols]
  simp [e3Impl, matrixInProof_36, matrixInProof_37, one_apply]
end
end MixedShimura.RankTransposeToCTheory
