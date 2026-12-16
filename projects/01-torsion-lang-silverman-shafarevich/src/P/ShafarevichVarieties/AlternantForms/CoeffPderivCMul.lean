import P.ShafarevichVarieties.AlternantForms.Tangent2
noncomputable section
open MvPolynomial SmoothHypersurfaces
namespace ProjectiveVarieties.MatrixDetCondition
variable {s N d : ℕ} {A : Type} [CommRing A]
def primrecGtUnpair_2 : LieSubmoduleSubmoduleCondition_2 s N A →ₐ[A] MvPolynomial (Fin s × Fin N) (AddSubmonoidSubmoduleCarrier N A) := aeval fun q => Fin.cases (C (X q.2)) (fun l => X (l, q.2)) q.1
theorem coeffIdentity_179 (F : LieSubmoduleSubmoduleCondition_2 s N A) (β : CardZModCondition s N d) : valueEqZero_11 d F β = (primrecGtUnpair_2 F).coeff β.1 := rfl
theorem aevalXSuccIdentityEq (i : Fin N) : primrecGtUnpair_2 (X (0, i) : LieSubmoduleSubmoduleCondition_2 s N A) = C (X i) := aeval_X _ _
theorem succIdentity_5 (l : Fin s) (i : Fin N) : primrecGtUnpair_2 (X (l.succ, i) : LieSubmoduleSubmoduleCondition_2 s N A) = X (l, i) := aeval_X _ _
theorem aevalCElimInrEq (a : A) : primrecGtUnpair_2 (C a : LieSubmoduleSubmoduleCondition_2 s N A) = C (C a) := aeval_C _ _
def ex (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) : elimInr s N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun q => Fin.cases (α q.2) (fun l => β (l, q.2)) q.1
theorem valueNeZero_15 (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) (i : Fin N) : ex β α (0, i) = α i := rfl
theorem expBound_6 (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) (l : Fin s) (i : Fin N) : ex β α (l.succ, i) = β (l, i) := rfl
theorem existsFinsuppEquivFunOnFinite (γ : elimInr s N →₀ ℕ) : ∃ β α, ex β α = γ :=
  ⟨Finsupp.equivFunOnFinite.symm fun q => γ (q.1.succ, q.2), Finsupp.equivFunOnFinite.symm fun i => γ (0, i),
    Finsupp.ext fun ⟨l, i⟩ => Fin.cases rfl (fun _ => rfl) l⟩
theorem injectiveInProof_91 {β β' : Fin s × Fin N →₀ ℕ} {α α' : Fin N →₀ ℕ} (h : ex β α = ex β' α') : β = β' ∧ α = α' :=
  ⟨Finsupp.ext fun q => DFunLike.congr_fun h (q.1.succ, q.2), Finsupp.ext fun i => DFunLike.congr_fun h (0, i)⟩
theorem polynomialEqRename (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) (c : A) : primrecGtUnpair_2 (monomial (ex β α) c) = monomial β (monomial α c) := by
  simp only [monomial_eq, Finsupp.prod_pow, map_mul, map_prod, map_pow, Fintype.prod_prod_type, Fin.prod_univ_succ, aevalXSuccIdentityEq, succIdentity_5, aevalCElimInrEq, valueNeZero_15, expBound_6,
    mul_assoc]
theorem prodGt (F : LieSubmoduleSubmoduleCondition_2 s N A) (β α) : ((primrecGtUnpair_2 F).coeff β).coeff α = F.coeff (ex β α) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, MvPolynomial.coeff_add, hp, hq]
  | monomial γ c =>
    obtain ⟨β', α', rfl⟩ := existsFinsuppEquivFunOnFinite γ
    rw [polynomialEqRename, coeff_monomial, coeff_monomial]
    by_cases h : β' = β
    · subst h
      rw [if_pos rfl, coeff_monomial]
      exact if_congr ⟨fun h => h ▸ rfl, fun h => (injectiveInProof_91 h).2⟩ rfl rfl
    · rw [if_neg h, if_neg fun e => h (injectiveInProof_91 e).1]
      rfl
theorem wt {σ : Type} [Fintype σ] (β : σ →₀ ℕ) : Finsupp.weight (1 : σ → ℕ) β = ∑ i, β i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp
theorem minpolyIdentity {β : Fin s × Fin N →₀ ℕ} {α : Fin N →₀ ℕ} (h : ex β α ∈ elimInr_3 s N d) : ∑ i, α i = d ∧ ∑ q, β q = s * d := by
  have := (Finset.mem_filter.1 h).2
  refine ⟨this 0, ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun l _ => show ∑ i, β (l, i) = d from this l.succ]
  simp
theorem hom {F : LieSubmoduleSubmoduleCondition_2 s N A} (h : SupportElimInrCondition d F) : (primrecGtUnpair_2 F).IsHomogeneous (s * d) := fun β n => by
  obtain ⟨α, hα⟩ := ne_zero_iff.1 n
  exact (wt β).trans (minpolyIdentity (h (mem_support_iff.2 (prodGt F β α ▸ hα)))).2
theorem aevalIdentity_2 {F : LieSubmoduleSubmoduleCondition_2 s N A} (h : (primrecGtUnpair_2 F).IsHomogeneous (s * d)) (T : AddSubmonoidSubmoduleCarrier N A →ₐ[A] AddSubmonoidSubmoduleCarrier N A) (β) :
    T ((primrecGtUnpair_2 F).coeff β) ∈ Submodule.span A (Set.range fun β => T (valueEqZero_11 d F β)) := by
  by_cases z : (primrecGtUnpair_2 F).coeff β = 0
  · rw [z, map_zero]
    exact zero_mem _
  · exact Submodule.subset_span ⟨⟨β, Finset.mem_finsuppAntidiag.2 ⟨(wt β).symm.trans (h z), Finset.subset_univ _⟩⟩, rfl⟩
def psImpl (g : Matrix (Fin N) (Fin N) A) : MvPolynomial (Fin s × Fin N) (AddSubmonoidSubmoduleCarrier N A) →ₐ[AddSubmonoidSubmoduleCarrier N A] MvPolynomial (Fin s × Fin N) (AddSubmonoidSubmoduleCarrier N A) :=
  aeval fun q => map C (∑ j, C (g q.2 j) * X (q.1, j))
theorem coeffMemU (g : Matrix (Fin N) (Fin N) A) {Q : MvPolynomial (Fin s × Fin N) (AddSubmonoidSubmoduleCarrier N A)} {U : Submodule A (AddSubmonoidSubmoduleCarrier N A)} (h : ∀ β, Q.coeff β ∈ U) (β) :
    (psImpl g Q).coeff β ∈ U := by
  rw [psImpl, aeval_def, eval₂_eq', coeff_sum]
  refine sum_mem fun γ _ => ?_
  simp only [← map_pow, ← map_prod]
  rw [algebraMap_eq, coeff_C_mul, coeff_map, mul_comm, C_mul']
  exact U.smul_mem _ (h γ)
theorem qIdentity_42 {g h : Matrix (Fin N) (Fin N) A} (e : g * h = 1) (Q : MvPolynomial (Fin s × Fin N) (AddSubmonoidSubmoduleCarrier N A)) : psImpl h (psImpl g Q) = Q := by
  refine AlgHom.congr_fun (φ₁ := (psImpl h).comp (psImpl g)) (φ₂ := AlgHom.id _ _) (algHom_ext fun q => ?_) Q
  simp only [psImpl, AlgHom.comp_apply, aeval_X, map_sum, map_mul, map_C, map_X, aeval_C, algebraMap_eq, AlgHom.id_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_mul, ← map_sum, ← Matrix.mul_apply, e, Matrix.one_apply]
  rw [Finset.sum_eq_single q.2 (fun j _ n => by simp [n.symm]) (by simp)]
  simp
theorem isHomogeneousInProof_79 (g : Matrix (Fin N) (Fin N) A) {Q : MvPolynomial (Fin s × Fin N) (AddSubmonoidSubmoduleCarrier N A)} {n : ℕ} (h : Q.IsHomogeneous n) : (psImpl g Q).IsHomogeneous n :=
  one_mul n ▸ h.aeval _ fun q => IsHomogeneous.map (IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _) _
def constantCoeffEqAdd (g : Matrix (Fin N) (Fin N) A) : AddSubmonoidSubmoduleCarrier N A →ₐ[A] AddSubmonoidSubmoduleCarrier N A := aeval fun i => ∑ j, C (g i j) * X j
theorem aevalIdentity_520 (g : Matrix (Fin N) (Fin N) A) (F : LieSubmoduleSubmoduleCondition_2 s N A) : primrecGtUnpair_2 (aevalInProof g F) = psImpl g (map (constantCoeffEqAdd g : AddSubmonoidSubmoduleCarrier N A →+* AddSubmonoidSubmoduleCarrier N A) (primrecGtUnpair_2 F)) := by
  unfold aevalInProof
  induction F using MvPolynomial.induction_on with
  | C a => simp [aevalCElimInrEq, psImpl, constantCoeffEqAdd]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p q hp =>
    obtain ⟨l, i⟩ := q
    simp only [map_mul, hp]
    refine congrArg _ (Fin.cases ?_ (fun l => ?_) l) <;> simp [aevalXSuccIdentityEq, succIdentity_5, aevalCElimInrEq, psImpl, constantCoeffEqAdd]
theorem pderivEqZero_2 (F : LieSubmoduleSubmoduleCondition_2 s N A) (i : Fin N) (β) : (primrecGtUnpair_2 (pderiv (0, i) F)).coeff β = pderiv i ((primrecGtUnpair_2 F).coeff β) := by
  ext α
  rw [prodGt, coeff_pderiv, coeff_pderiv, prodGt, valueNeZero_15]
  refine congrArg (F.coeff · * _) (Finsupp.ext fun ⟨l, j⟩ => Fin.cases ?_ (fun l => ?_) l) <;>
    simp [valueNeZero_15, expBound_6, Finsupp.single_apply, (Fin.succ_ne_zero _).symm]
theorem pderivEqCoeff_3 (F : LieSubmoduleSubmoduleCondition_2 s N A) (l : Fin s) (i : Fin N) (β) :
    (primrecGtUnpair_2 (pderiv (l.succ, i) F)).coeff β = ((β (l, i) : A) + 1) • (primrecGtUnpair_2 F).coeff (β + Finsupp.single (l, i) 1) := by
  ext α
  rw [prodGt, coeff_pderiv, MvPolynomial.coeff_smul, prodGt, expBound_6, smul_eq_mul, mul_comm]
  refine congrArg (_ * F.coeff ·) (Finsupp.ext fun ⟨l, j⟩ => Fin.cases ?_ (fun l => ?_) l) <;>
    simp [valueNeZero_15, expBound_6, Finsupp.single_apply]
theorem rangeEqIdeal : ElimInrCoeffCondition := by
  classical
  refine fun s N d => ⟨⟨fun β => ex β.1, fun γ h => ?_, fun A _ F β => prodGt F β.1⟩, fun A _ F h => ⟨fun β α n =>
    (wt α).trans (minpolyIdentity (h (mem_support_iff.2 (prodGt F β.1 α ▸ n)))).1, fun g => le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun Y β => ?_⟩⟩
  · obtain ⟨β, α, rfl⟩ := existsFinsuppEquivFunOnFinite γ
    exact ⟨⟨β, Finset.mem_finsuppAntidiag.2 ⟨(minpolyIdentity h).2, Finset.subset_univ _⟩⟩, α, rfl⟩
  · rintro _ ⟨β, rfl⟩
    rw [coeffIdentity_179, aevalIdentity_520]
    exact coeffMemU _ (fun β => by rw [coeff_map]; exact aevalIdentity_2 (hom h) (constantCoeffEqAdd g.val) β) _
  · rintro _ ⟨β, rfl⟩
    have := coeffMemU (g⁻¹).val (aevalIdentity_2 (F := aevalInProof g.val F) (d := d) (aevalIdentity_520 g.val F ▸ isHomogeneousInProof_79 _ ((hom h).map _)) (AlgHom.id _ _)) β.1
    rwa [aevalIdentity_520, qIdentity_42 g.mul_inv, coeff_map] at this
  · simp only [coeffIdentity_179, instMulActionInProof, arithmeticActionImpl, Fin.sum_univ_succ, map_add, map_sum, map_mul, aevalCElimInrEq, aevalXSuccIdentityEq, succIdentity_5, MvPolynomial.coeff_add, coeff_sum, coeff_C_mul, pderivEqZero_2,
      add_sub_cancel_left]
    refine sum_mem fun l _ => sum_mem fun i _ => sum_mem fun j _ => ?_
    rw [C_mul', coeff_X_mul']
    split_ifs
    · rw [pderivEqCoeff_3]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (aevalIdentity_2 (hom h) (AlgHom.id _ _) _))
    · exact Submodule.smul_mem _ _ (zero_mem _)
end ProjectiveVarieties.MatrixDetCondition
