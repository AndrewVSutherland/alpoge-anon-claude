import P.ShafarevichVarieties.RegularPluriforms.NumberFieldFinrankCondition
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties.D.submonoidInProof
open MvPolynomial Matrix SmoothHypersurfaces ProjectiveVarieties.B
variable {K A B : Type} [Field K] [CommRing A] [CommRing B] {N q c d s : ℕ}

theorem valueEqZero_14 [CharZero K] (O : ValuationSubring K) (t : (2 : K)⁻¹ ∈ O) {g : Matrix (Fin N) (Fin N) ℚ}
    (h : ∃ g', g * g' = 1 ∧ ∀ i j, g i j ∈ Subring.closure {(2 : ℚ)⁻¹} ∧ g' i j ∈ Subring.closure {(2 : ℚ)⁻¹}) : ∃ u : GL (Fin N) O, ∀ i j, (u.val i j : K) = g i j := by
  obtain ⟨g', e, h⟩ := h
  have m : ∀ x ∈ Subring.closure {(2 : ℚ)⁻¹}, (x : K) ∈ O := (Subring.closure_le (t := O.toSubring.comap (Rat.castHom K))).2 (by
    rintro _ rfl
    simpa using t)
  have k : (Matrix.of fun i j => (⟨g i j, m _ (h i j).1⟩ : O)) * (Matrix.of fun i j => (⟨g' i j, m _ (h i j).2⟩ : O)) = 1 := Matrix.map_injective O.subtype_injective
    (((map_mul O.subtype.mapMatrix _ _).trans ((map_mul (Rat.castHom K).mapMatrix g g').symm.trans (by rw [e, map_one]))).trans (map_one O.subtype.mapMatrix).symm)
  exact ⟨⟨_, _, k, mul_eq_one_comm.1 k⟩, fun _ _ => rfl⟩
theorem genIdentity (v : GL (Fin q) A) (H : Fin q → AddSubmonoidSubmoduleCarrier N A) : gen (fun j => ∑ j', C (v.val j j') * H j') = gen H := by
  have l : ∀ (M : Matrix (Fin q) (Fin q) (AddSubmonoidSubmoduleCarrier N A)) H, gen (M *ᵥ H) ≤ gen H := fun M H => Ideal.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    exact (gen H).sum_mem (t := Finset.univ) fun i _ => (gen H).mul_mem_left (M j i) (Ideal.subset_span (s := Set.range H) ⟨i, rfl⟩))
  refine (l (v.val.map C) H).antisymm (le_of_eq_of_le ?_ (l ((v⁻¹).val.map C) (v.val.map C *ᵥ H)))
  rw [mulVec_mulVec, ← Matrix.map_mul, v.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
theorem valuationStrictBound (constantCoeffEqAdd : MvPolynomialIsHomogeneousCondition_3) (f : A →+* B) (g : Matrix (Fin N) (Fin N) A) (v : Fin q → A) (G : Fin q → AddSubmonoidSubmoduleCarrier N A) :
    map f (∑ j, C (v j) * subst g (G j)) = ∑ j, C (f (v j)) * subst (g.map f) (map f (G j)) := by
  simp only [map_sum, map_mul, map_C, ((constantCoeffEqAdd N A _).2.2.2.2.2.1 B f).1]
theorem aevalEquivEqMinpoly (f : A →+* B) (x : finsuppAntidiagUniv N d → A) : map f (submoduleSubfieldZMod_3 x) = submoduleSubfieldZMod_3 fun α => f (x α) := (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_monomial _ _ _)
theorem prodGt (x : finsuppAntidiagUniv N d → A) (β : Fin N →₀ ℕ) : (submoduleSubfieldZMod_3 x).coeff β = if h : β ∈ finsuppAntidiagUniv N d then x ⟨β, h⟩ else 0 := by
  rw [submoduleSubfieldZMod_3, coeff_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨β, h⟩ : finsuppAntidiagUniv N d) (fun α _ n => by rw [coeff_monomial, if_neg fun e => n (Subtype.ext e)]) (by simp), coeff_monomial, if_pos rfl]
  · exact Finset.sum_eq_zero fun α _ => by rw [coeff_monomial, if_neg fun e : α.1 = β => h (e ▸ α.2)]
theorem ringHomEqSupport {β : Fin N →₀ ℕ} : β ∈ finsuppAntidiagUniv N d ↔ β.degree = d := by simp [finsuppAntidiagUniv, Finsupp.degree_eq_sum]
theorem hom (x : finsuppAntidiagUniv N d → A) : (submoduleSubfieldZMod_3 x).IsHomogeneous d := .sum _ _ _ fun α _ => isHomogeneous_monomial _ (ringHomEqSupport.1 α.2)
theorem isHomogeneousIdentity {F : AddSubmonoidSubmoduleCarrier N A} (h : F.IsHomogeneous d) : submoduleSubfieldZMod_3 (fun α : finsuppAntidiagUniv N d => F.coeff α.1) = F := MvPolynomial.ext _ _ fun β => by
  rw [prodGt]
  split_ifs with k
  exacts [rfl, (h.coeff_eq_zero (mt ringHomEqSupport.2 k)).symm]

def inlInr_34 (z : (Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × finsuppAntidiagUniv N d → A) (j : Fin q) : AddSubmonoidSubmoduleCarrier N A :=
  ∑ j', C (z (.inl (.inr (j, j')))) * subst (Matrix.of fun k k' => z (.inl (.inl (k, k')))) (submoduleSubfieldZMod_3 fun α => z (.inr (j', α)))
attribute [local irreducible] finsuppAntidiagUniv submoduleSubfieldZMod_3 subst in
theorem aevalEqValuationSubring (constantCoeffEqAdd : MvPolynomialIsHomogeneousCondition_3) (smImpl : GenMoveCondition) (submoduleInProof_8 : IdealMoveCondition) (evalIdentity : ProjectiveVarietiesCondition_10) (N c d q : ℕ) (U : Fin q → AddSubmonoidSubmoduleCarrier N (MvPolynomial (Fin q × finsuppAntidiagUniv N d) ℚ)) (hU : ∀ j, U j = submoduleSubfieldZMod_3 fun α => X (j, α)) :
    ∃ (t : ℕ) (ψ : Fin t → MvPolynomial (Fin q × finsuppAntidiagUniv N d) ℚ) (a : Fin q × finsuppAntidiagUniv N d → MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × finsuppAntidiagUniv N d) ℚ) (e : Fin N × Fin N ⊕ Fin q × Fin q → ℚ),
      ∀ (K : Type) [Field K] [CharZero K], (∀ G : Fin q → AddSubmonoidSubmoduleCarrier N K, (∀ j, (G j).IsHomogeneous d) → ∃ y, ringHomBound U y = G) ∧ ∀ y : _ → K, (fun i => aeval (Sum.elim (Rat.cast ∘ e) y) (a i)) = y ∧
        (∀ O : ValuationSubring K, ((∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) ↔ SubtypeCondition c O (ringHomBound U y)) ∧ ∀ γ, (∀ j, ringHomBound U (fun i => aeval (Sum.elim γ y) (a i)) j =
          ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (ringHomBound U y j')) ∧ ∀ (O : ValuationSubring K) (u : GL (Fin N) O) (v : GL (Fin q) O),
            (∀ i j, (u.val i j : K) = γ (.inl (i, j))) → (∀ i j, (v.val i j : K) = γ (.inr (i, j))) → SubtypeCondition c O (ringHomBound U y) → SubtypeCondition c O (ringHomBound U fun i => aeval (Sum.elim γ y) (a i)) := by
  obtain ⟨E⟩ := evalIdentity N c d (Fin q)
  obtain ⟨F, hF⟩ : ∃ F : Fin q → AddSubmonoidSubmoduleCarrier N (MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × finsuppAntidiagUniv N d) ℚ), ∀ j, F j = inlInr_34 X j := ⟨_, fun _ => rfl⟩
  simp only [inlInr_34] at hF
  refine ⟨E.t, fun l => mvPolynomialInProof_133 U (E.φ l), fun i => (F i.1).coeff i.2.1, Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun k => if k.1 = k.2 then 1 else 0, fun K _ _ => ?_⟩
  have f : ∀ (y : _ → K) j, ringHomBound U y j = submoduleSubfieldZMod_3 fun α => y (j, α) := fun y j => by
    rw [ringHomBound, toAffinePoint, hU, aevalEquivEqMinpoly]; exact congrArg submoduleSubfieldZMod_3 (funext fun α => aeval_X (R := ℚ) y (j, α))
  have m : ∀ (y : _ → K) γ j, ringHomBound U (fun i : Fin q × finsuppAntidiagUniv N d => aeval (Sum.elim γ y) ((F i.1).coeff i.2.1)) j =
      ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (ringHomBound U y j') := fun y γ j => by
    rw [f]
    refine (aevalEquivEqMinpoly (aeval (Sum.elim γ y) : _ →ₐ[ℚ] K).toRingHom fun α : finsuppAntidiagUniv N d => (F j).coeff α.1).symm.trans ?_
    rw [isHomogeneousIdentity (by rw [hF]; exact .sum _ _ _ fun j' _ => ((constantCoeffEqAdd N _ _).2.2.1 _ d (hom _)).C_mul _), hF, valuationStrictBound constantCoeffEqAdd]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [f, aevalEquivEqMinpoly]
    congr 2
    exacts [aeval_X (R := ℚ) _ _, Matrix.ext fun _ _ => aeval_X (R := ℚ) _ _, congrArg submoduleSubfieldZMod_3 (funext fun α => aeval_X (R := ℚ) (Sum.elim γ y) (.inr (j', α)))]
  refine ⟨fun G h => ⟨fun i => (G i.1).coeff i.2.1, funext fun j => (f _ j).trans (isHomogeneousIdentity (h j))⟩, fun y => ⟨funext fun i => ?_, fun O => ?_, fun γ => ⟨m y γ, ?_⟩⟩⟩
  · have k := congrArg (·.coeff i.2.1) (m y (Rat.cast ∘ Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun k => if k.1 = k.2 then 1 else 0) i.1)
    rw [show (Matrix.of fun k k' => ((Rat.cast : ℚ → K) ∘ Sum.elim (fun k : Fin N × Fin N => if k.1 = k.2 then 1 else 0) fun k : Fin q × Fin q => if k.1 = k.2 then 1 else 0) (.inl (k, k'))) = 1 from
      Matrix.ext fun k k' => by simp [one_apply, apply_ite (Rat.cast : ℚ → K)], Finset.sum_eq_single i.1 (fun j _ n => by simp [n.symm]) (by simp), (constantCoeffEqAdd N K _).1, f, f] at k
    simpa [prodGt] using k
  · rw [E.good K O _ fun j => f y j ▸ hom _]
    refine and_congr ⟨fun h j α => ?_, fun h i => by simpa [f, prodGt] using h i.1 i.2.1⟩ (exists_congr fun l => Eq.congr_left (congrArg O.valuation (RingHom.congr_fun
      (show (aeval y : _ →ₐ[ℚ] K).toRingHom.comp (mvPolynomialInProof_133 U) = mvPolynomialInProof_133 (ringHomBound U y) from ringHom_ext (fun r => by simp) fun i => by simp [mvPolynomialInProof_133, toAffinePoint, coeff_map]) (E.φ l))))
    rw [f, prodGt]
    split_ifs
    exacts [h _, O.zero_mem]
  · rintro O u v hu hvImpl ⟨G, e, r⟩
    refine ⟨fun j => ∑ j', C (v.val j j') * subst u.val (G j'), funext fun j => ?_, (smImpl N c O _ _ G _ u ((genIdentity v _).trans ((submoduleInProof_8 N O ⊥ u).2.2.2.2.1 _ G))).1 r⟩
    rw [m, ← e, toAffinePoint, valuationStrictBound constantCoeffEqAdd]
    exact Finset.sum_congr rfl fun j' _ => by rw [← hvImpl, show (Matrix.of fun i i' => γ (.inl (i, i'))) = u.val.map O.subtype from Matrix.ext fun i i' => (hu i i').symm]; rfl

theorem linearIndependentGtSubmodule (tb : ElimInrCoeffCondition) (smImpl : GenMoveCondition) (submoduleInProof_8 : IdealMoveCondition) (O : ValuationSubring K) {a : O} (u : IsUnit a) {F : LieSubmoduleSubmoduleCondition_2 s N K} (h : ProjectiveVarieties.MvPolynomialSubtypeCondition c d O F) : ProjectiveVarieties.MvPolynomialSubtypeCondition c d O (C (a : K) * F) := by
  obtain ⟨F, rfl, r, I, k⟩ := h
  obtain ⟨⟨e, -, t⟩, -⟩ := tb s N d
  have p : ∀ β, valueEqZero_11 d (C a * F) β = C a * valueEqZero_11 d F β := fun β => MvPolynomial.ext _ _ fun α => by rw [t, coeff_C_mul, coeff_C_mul, t]
  refine ⟨C a * F, by rw [map_mul, map_C]; rfl, (smImpl N c O _ _ _ _ 1 (Eq.trans (le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)) (submoduleInProof_8 N O _ 1).1.symm)).1 r, I, ?_⟩
  · rintro _ ⟨β, rfl⟩
    exact p β ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨β, rfl⟩)
  · rintro _ ⟨β, rfl⟩
    exact (Ideal.unit_mul_mem_iff_mem _ (u.map C)).1 (Ideal.subset_span ⟨β, p β⟩)
  · rw [show matrixInProof_85 I (C a * F) = a • matrixInProof_85 I F from Matrix.ext fun x y => by
      simp only [matrixInProof_85, of_apply, Matrix.smul_apply, pderiv_C_mul, mul_left_comm _ (C a), ← Finset.mul_sum, coeff_C_mul, smul_eq_mul], det_smul]
    exact (u.pow _).mul k

theorem memSupportIffCoeffSum (f : A →+* B) (x : elimInr_3 s N d → A) : map f (elimInrMonomial x) = elimInrMonomial fun α => f (x α) := (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_monomial _ _ _)
def inlInr_6 (z : (Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ elimInr_3 s N d → A) : LieSubmoduleSubmoduleCondition_2 s N A :=
  C (z (.inl (.inr (0, 0)))) * aevalInProof (Matrix.of fun i j => z (.inl (.inl (i, j)))) (elimInrMonomial fun α => z (.inr α))
attribute [local irreducible] elimInr_3 elimInrMonomial aevalInProof
theorem inrIdentity (ms : AevalCondition_4) (tb : ElimInrCoeffCondition) (smImpl : GenMoveCondition) (submoduleInProof_8 : IdealMoveCondition) (existsCastSubmatrix : ValuationSubringAevalCondition_3) (s N c d : ℕ) :
    ∃ (a : elimInr_3 s N d → MvPolynomial ((Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ elimInr_3 s N d) ℚ) (e : Fin N × Fin N ⊕ Fin 1 × Fin 1 → ℚ), ∀ (K : Type) [Field K] [CharZero K] (y : elimInr_3 s N d → K),
      (fun i => aeval (Sum.elim (Rat.cast ∘ e) y) (a i)) = y ∧ ∀ γ, elimInrMonomial (fun i => aeval (Sum.elim γ y) (a i)) = C (γ (.inr (0, 0))) * aevalInProof (Matrix.of fun i j => γ (.inl (i, j))) (elimInrMonomial y) ∧
        ∀ (O : ValuationSubring K) (u : GL (Fin N) O) (v : GL (Fin 1) O), (∀ i j, (u.val i j : K) = γ (.inl (i, j))) → (∀ i j, (v.val i j : K) = γ (.inr (i, j))) →
          ProjectiveVarieties.MvPolynomialSubtypeCondition c d O (elimInrMonomial y) → ProjectiveVarieties.MvPolynomialSubtypeCondition c d O (elimInrMonomial fun i => aeval (Sum.elim γ y) (a i)) := by
  obtain ⟨F, hF⟩ : ∃ F : LieSubmoduleSubmoduleCondition_2 s N (MvPolynomial ((Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ elimInr_3 s N d) ℚ), F = inlInr_6 X := ⟨_, rfl⟩
  rw [inlInr_6] at hF
  have mu : SupportElimInrCondition d F := fun α k => by
    rw [mem_support_iff, hF, coeff_C_mul] at k
    exact ((ms s N _ _).2.2.2.1 d ((ms s N _ 0).2.2.2.2.1 d _).1).1 _ (mem_support_iff.2 (right_ne_zero_of_mul k))
  refine ⟨fun i => F.coeff i.1, Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun _ => 1, fun K _ _ y => ?_⟩
  have m : ∀ γ, elimInrMonomial (fun i : elimInr_3 s N d => aeval (Sum.elim γ y) (F.coeff i.1)) = C (γ (.inr (0, 0))) * aevalInProof (Matrix.of fun i j => γ (.inl (i, j))) (elimInrMonomial y) := fun γ => by
    refine (memSupportIffCoeffSum (aeval (Sum.elim γ y) : _ →ₐ[ℚ] K).toRingHom fun i : elimInr_3 s N d => F.coeff i.1).symm.trans ?_
    rw [((ms s N _ F).2.2.2.1 d mu).2.2.2, hF, map_mul, map_C, ((ms s N _ _).2.2.2.2.2.1 K _).1, memSupportIffCoeffSum]
    congr 2
    exacts [aeval_X (R := ℚ) _ _, Matrix.ext fun _ _ => aeval_X (R := ℚ) _ _, congrArg elimInrMonomial (funext fun α => aeval_X (R := ℚ) (Sum.elim γ y) (.inr α))]
  refine ⟨funext fun i => ?_, fun γ => ⟨m γ, fun O u v hu hvImpl h => ?_⟩⟩
  · have k := congrArg (·.coeff i.1) (m (Rat.cast ∘ Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun _ => 1))
    rw [show (Matrix.of fun k k' => ((Rat.cast : ℚ → K) ∘ Sum.elim (fun k : Fin N × Fin N => if k.1 = k.2 then 1 else 0) fun _ : Fin 1 × Fin 1 => 1) (.inl (k, k'))) = 1 from
      Matrix.ext fun k k' => by simp [one_apply, apply_ite (Rat.cast : ℚ → K)], (ms s N K _).1] at k
    simpa [((ms s N K 0).2.2.2.2.1 d _).2] using k
  · rw [m, ← hvImpl, show (Matrix.of fun i i' => γ (.inl (i, i'))) = (Matrix.GeneralLinearGroup.map O.subtype u).val from Matrix.ext fun i i' => (hu i i').symm]
    exact linearIndependentGtSubmodule tb smImpl submoduleInProof_8 O (by simpa using (Matrix.isUnit_iff_isUnit_det _).1 v.isUnit) (existsCastSubmatrix s N c d K O _ _ ((ms s N K 0).2.2.2.2.1 d y).1 (fun i j => ⟨(u.val i j).2, ((u⁻¹).val i j).2⟩) h)
end ProjectiveVarieties.D.submonoidInProof
