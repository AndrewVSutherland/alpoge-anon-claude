import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData

set_option autoImplicit false
noncomputable section
open MvPolynomial Equiv Function
namespace ProjectiveVarieties
namespace IntermediateFieldFiniteDimensional_3
variable {s N : ℕ} {L : Type} [Field L]

theorem zeroLocusGt {σ R : Type} [CommRing R] (m : σ →₀ ℕ) : (0 : MvPolynomial σ R).coeff m = 0 := rfl
theorem caImpl {σ R : Type} [CommRing R] (m : σ →₀ ℕ) (p q : MvPolynomial σ R) : (p + q).coeff m = p.coeff m + q.coeff m := by simp
abbrev matrixInProof_7 (s N : ℕ) : Type := Fin (s + 1) → Fin N →₀ ℕ
def idealIdentity (α : matrixInProof_7 s N) : elimInr s N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun q => α q.1 q.2
def tendstoGtCoeff (α : matrixInProof_7 s N) : Fin s × Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun q => α q.1.succ q.2
theorem idealIdentityIdentity_13 (γ : elimInr s N →₀ ℕ) : ∃ α, idealIdentity α = γ :=
  ⟨fun l => Finsupp.equivFunOnFinite.symm fun i => γ (l, i), Finsupp.ext fun _ => rfl⟩
theorem filterIff_6 (α α' : matrixInProof_7 s N) : idealIdentity α = idealIdentity α' ↔ tendstoGtCoeff α = tendstoGtCoeff α' ∧ α 0 = α' 0 :=
  ⟨fun h => ⟨Finsupp.ext fun q => DFunLike.congr_fun h (q.1.succ, q.2), Finsupp.ext fun i => DFunLike.congr_fun h (0, i)⟩,
    fun h => Finsupp.ext fun q => Fin.cases (motive := fun l => α l q.2 = α' l q.2) (DFunLike.congr_fun h.2 q.2)
      (fun l => DFunLike.congr_fun h.1 (l, q.2)) q.1⟩
def ev (F : LieSubmoduleSubmoduleCondition_2 s N L) : MvPolynomial (Fin s × Fin N) (AddSubmonoidSubmoduleCarrier N L) :=
  eval₂ (C.comp C) (fun q : elimInr s N => Fin.cases (C (X q.2)) (fun l => X (l, q.2)) q.1) F
theorem depMemFinsupp_2 (α : matrixInProof_7 s N) (c : L) : ev (monomial (idealIdentity α) c) = monomial (tendstoGtCoeff α) (monomial (α 0) c) := by
  rw [ev, eval₂_monomial, monomial_eq, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type,
    Fin.prod_univ_succ, Fintype.prod_prod_type, map_mul, map_prod, mul_assoc]
  simp only [map_pow]
  rfl
theorem co (F : LieSubmoduleSubmoduleCondition_2 s N L) (α : matrixInProof_7 s N) : ((ev F).coeff (tendstoGtCoeff α)).coeff (α 0) = F.coeff (idealIdentity α) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial γ c =>
    obtain ⟨β, rfl⟩ := idealIdentityIdentity_13 γ
    rw [depMemFinsupp_2, coeff_monomial, coeff_monomial]
    by_cases h : tendstoGtCoeff β = tendstoGtCoeff α
    · simp only [if_pos h, coeff_monomial, filterIff_6, h, true_and, if_true]
    · simp only [filterIff_6, h, false_and, if_false, zeroLocusGt]
  | add p q a b => rw [show ev (p + q) = ev p + ev q from eval₂_add _ _, caImpl, caImpl, caImpl, a, b]

def IsAlgebraicSubringCondition (T : matrixInProof_7 s N → L) : Prop := ∀ α (π : Perm (Fin (s + 1))), T (α ∘ π) = ((Perm.sign π : ℤ) : L) * T α
def submoduleInProof_25 (V : Submodule L (AddSubmonoidSubmoduleCarrier N L)) (T : matrixInProof_7 s N → L) (l : Fin (s + 1)) : Prop := ∀ α, ∃ f ∈ V, ∀ a, f.coeff a = T (update α l a)

theorem coeffGt {F : LieSubmoduleSubmoduleCondition_2 s N L} (h : ∀ π : Perm (Fin (s + 1)), rename (Prod.map π id) F = Perm.sign π • F) : IsAlgebraicSubringCondition fun α => F.coeff (idealIdentity α) := by
  intro α π
  have i : Injective (Prod.map π id : elimInr s N → elimInr s N) := π.injective.prodMap injective_id
  have e : (idealIdentity (α ∘ π)).mapDomain (Prod.map π id) = idealIdentity α := Finsupp.ext fun q => by
    obtain ⟨l, j⟩ := q
    obtain ⟨l, rfl⟩ := π.surjective l
    exact Finsupp.mapDomain_apply_of_injective i (idealIdentity (α ∘ π)) (l, j)
  have := coeff_rename_mapDomain _ i F (idealIdentity (α ∘ π))
  rw [e, h] at this
  show F.coeff _ = _ * F.coeff _
  rw [← this]
  rcases Int.units_eq_one_or (Perm.sign π) with k | k <;> simp [k]
theorem submoduleGtCoeff {d : ℕ} {F : LieSubmoduleSubmoduleCondition_2 s N L} (m : SupportElimInrCondition d F) {V : Submodule L (AddSubmonoidSubmoduleCarrier N L)} (h : ∀ β, valueEqZero_11 d F β ∈ V) :
    submoduleInProof_25 V (fun α => F.coeff (idealIdentity α)) 0 := fun α => by
  have e : ∀ a, ((ev F).coeff (tendstoGtCoeff α)).coeff a = F.coeff (idealIdentity (update α 0 a)) := fun a => by
    have t : tendstoGtCoeff (update α 0 a) = tendstoGtCoeff α := Finsupp.ext fun q => DFunLike.congr_fun (update_of_ne (Fin.succ_ne_zero q.1) a α) q.2
    rw [← co, t, update_self]
  refine ⟨_, ?_, e⟩
  by_cases z : (ev F).coeff (tendstoGtCoeff α) = 0
  · rw [z]; exact zero_mem _
  obtain ⟨a, ha⟩ := ne_zero_iff.1 z
  rw [e] at ha
  have k := (Finset.mem_filter.1 (m (mem_support_iff.2 ha))).2
  refine h ⟨tendstoGtCoeff α, Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩⟩
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun l _ => (show ∑ i, tendstoGtCoeff α (l, i) = d from (Finset.sum_congr rfl fun i _ =>
    (DFunLike.congr_fun (update_of_ne (Fin.succ_ne_zero l) a α) i).symm).trans (k l.succ))]
  simp
variable {V : Submodule L (AddSubmonoidSubmoduleCarrier N L)} {T : matrixInProof_7 s N → L}
theorem idealInProof (a : IsAlgebraicSubringCondition T) (h : submoduleInProof_25 V T 0) (l : Fin (s + 1)) : submoduleInProof_25 V T l := fun α => by
  obtain ⟨f, hf, e⟩ := h (α ∘ swap 0 l)
  refine ⟨_, V.smul_mem ((Perm.sign (swap 0 l) : ℤ) : L) hf, fun x => ?_⟩
  rw [coeff_smul, e, smul_eq_mul, ← a]
  congr 1
  funext y
  by_cases k : y = l
  · rw [k, comp_apply, swap_apply_right, update_self, update_self]
  · rw [update_of_ne k, comp_apply, update_of_ne fun e => k ((swap 0 l).injective (e.trans (swap_apply_right 0 l).symm)),
      comp_apply, swap_apply_self]
theorem rep [CharZero L] (a : IsAlgebraicSubringCondition T) {α : matrixInProof_7 s N} {i j : Fin (s + 1)} (e : α i = α j) (n : i ≠ j) : T α = 0 := by
  have h := a α (swap i j)
  rw [show α ∘ swap i j = α from funext (apply_swap_eq_self e), Perm.sign_swap n] at h
  have h2 : T α = -T α := h.trans (by simp)
  exact (mul_eq_zero.1 (show (2 : L) * T α = 0 by linear_combination h2)).resolve_left two_ne_zero
theorem toPIdentity [CharZero L] (a : IsAlgebraicSubringCondition T) (h : submoduleInProof_25 V T 0) {α₀ : matrixInProof_7 s N} (z : ∀ f ∈ V, (∀ j, f.coeff (α₀ j) = 0) → f = 0) (t : T α₀ = 0)
    (α : matrixInProof_7 s N) : T α = 0 := by
  have : ∀ S : Finset (Fin (s + 1)), ∀ α : matrixInProof_7 s N, (∀ l ∉ S, ∃ j, α l = α₀ j) → T α = 0 := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      intro α k
      choose σ hσ using fun l => k l (Finset.notMem_empty l)
      by_cases i : Injective σ
      · rw [show α = α₀ ∘ Equiv.ofBijective σ (Finite.injective_iff_bijective.1 i) from funext hσ, a, t, mul_zero]
      · obtain ⟨i, j, e, n⟩ := not_injective_iff.1 i
        exact rep a (by rw [hσ, hσ, e]) n
    | insert l S _ ih =>
      intro α k
      obtain ⟨f, hf, e⟩ := idealInProof a h l α
      have := z f hf fun j => (e _).trans (ih _ fun l' n => by
        by_cases c : l' = l
        · exact ⟨j, by rw [c, update_self]⟩
        · rw [update_of_ne c]
          exact k l' fun m => (Finset.mem_insert.1 m).elim c n)
      rw [← update_eq_self l α, ← e, this, zeroLocusGt]
  exact this Finset.univ α fun l n => (n (Finset.mem_univ l)).elim
theorem aevalEqSpan [FiniteDimensional L V] (r : Module.finrank L V ≤ s + 1) {α₀ : matrixInProof_7 s N} {G : Fin (s + 1) → AddSubmonoidSubmoduleCarrier N L} (m : ∀ j, G j ∈ V)
    {t : Fin (s + 1) → L} (t0 : ∀ j, t j ≠ 0) (e : ∀ j l, (G j).coeff (α₀ l) = if j = l then t j else 0) :
    Submodule.span L (Set.range G) = V ∧ ∀ f ∈ V, (∀ j, f.coeff (α₀ j) = 0) → f = 0 := by
  have c : ∀ g : Fin (s + 1) → L, (∀ l, (∑ j, g j • G j).coeff (α₀ l) = 0) → ∀ l, g l = 0 := fun g h l => by
    have := h l
    simp only [coeff_sum, coeff_smul, e, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact (mul_eq_zero.1 this).resolve_right (t0 l)
  have li : LinearIndependent L G := Fintype.linearIndependent_iff.2 fun g h => c g fun l => by rw [h, zeroLocusGt]
  have q : Submodule.span L (Set.range G) = V := Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.range_subset_iff.2 m))
    (by rw [finrank_span_eq_card li, Fintype.card_fin]; exact r)
  refine ⟨q, fun f hf h => ?_⟩
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 (q.ge hf)
  exact Finset.sum_eq_zero fun j _ => by rw [c g h j, zero_smul]
end IntermediateFieldFiniteDimensional_3
open IntermediateFieldFiniteDimensional_3

theorem memSubmoduleMap : InrGtFlowData → EtaleCoordinatesSourceCondition_2 := by
  intro K s N n d a b L _ _ F h
  have mem : ∀ f, f ∈ Submodule.span L (Set.range (valueEqZero_11 d F)) ↔ f ∈ colLeSpan d F ∧ f.IsHomogeneous d := fun f =>
    ⟨fun m => (Submodule.span_le (p := (colLeSpan d F).restrictScalars L ⊓ homogeneousSubmodule (Fin N) L d)).2 (Set.range_subset_iff.2 fun β =>
      ⟨(K.sat N L _).1 (Ideal.subset_span ⟨β, rfl⟩), h.nice.1.1 β⟩) m, fun m => h.nice.2.2.2 f m.1 m.2⟩
  have fd := FiniteDimensional.span_of_finite L (Set.finite_range (valueEqZero_11 d F))
  have a1 := coeffGt h.alt
  have s1 := submoduleGtCoeff h.valueEqZero_17 (V := Submodule.span L (Set.range (valueEqZero_11 d F))) fun β => Submodule.subset_span ⟨β, rfl⟩
  have rk := h.rank
  generalize Submodule.span L (Set.range (valueEqZero_11 d F)) = V at mem fd s1 rk
  obtain ⟨γ, t0⟩ := ne_zero_iff.1 h.ne
  obtain ⟨α₀, rfl⟩ := idealIdentityIdentity_13 γ
  choose G mG hDLeG using fun l => idealInProof a1 s1 l α₀
  have e : ∀ j l, (G j).coeff (α₀ l) = if j = l then F.coeff (idealIdentity α₀) else 0 := fun j l => by
    rw [hDLeG]
    split_ifs with c
    · rw [c, update_eq_self]
    · exact rep a1 (by rw [update_self, update_of_ne (Ne.symm c)]) c
  obtain ⟨q, z⟩ := aevalEqSpan rk mG (fun _ => t0) e
  obtain ⟨p1, p2, p3Impl, -, primrecGt, mulVecAddMulVecSmul, -⟩ := K.inrGt_2 s N d L G fun j => ((mem _).1 (mG j)).2
  have a2 := coeffGt p2
  have s2 := submoduleGtCoeff p1 (V := V) fun β => q.le (p3Impl β)
  have u := toPIdentity (T := fun α => F.coeff (idealIdentity α₀) * (inrGt_2 G).coeff (idealIdentity α) - (inrGt_2 G).coeff (idealIdentity α₀) * F.coeff (idealIdentity α))
    (fun α π => by have x := a1 α π; have y := a2 α π; beta_reduce at x y ⊢; rw [x, y]; ring)
    (fun α => by
      obtain ⟨f, hf, x⟩ := s1 α
      obtain ⟨g, hg, y⟩ := s2 α
      exact ⟨_, sub_mem (V.smul_mem (F.coeff (idealIdentity α₀)) hg) (V.smul_mem ((inrGt_2 G).coeff (idealIdentity α₀)) hf), fun a => by
        rw [coeff_sub, coeff_smul, coeff_smul, x, y]; rfl⟩) z (by ring)
  have t1 : (inrGt_2 G).coeff (idealIdentity α₀) ≠ 0 := fun k => by
    obtain ⟨γ, hγ⟩ := primrecGt α₀
    obtain ⟨β, rfl⟩ := idealIdentityIdentity_13 γ
    have := u β
    rw [show (Matrix.of fun j l => (G j).coeff (α₀ l)) = Matrix.diagonal fun _ => F.coeff (idealIdentity α₀) from Matrix.ext e, Matrix.det_diagonal] at hγ
    rw [k, zero_mul, sub_zero, hγ] at this
    exact mul_ne_zero t0 (Finset.prod_ne_zero_iff.2 fun _ _ => t0) this
  obtain ⟨c, c0, c1⟩ : ∃ c : Fin (s + 1) → L, (∀ j, c j ≠ 0) ∧ ∏ j, c j = F.coeff (idealIdentity α₀) / (inrGt_2 G).coeff (idealIdentity α₀) :=
    ⟨Fin.cons (F.coeff (idealIdentity α₀) / (inrGt_2 G).coeff (idealIdentity α₀)) fun _ => 1, Fin.cases (div_ne_zero t0 t1) fun _ => one_ne_zero,
      by simp [Fin.prod_univ_succ]⟩
  have p := mulVecAddMulVecSmul (Matrix.diagonal c)
  simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.det_diagonal, c1] at p
  refine ⟨fun j => c j • G j, MvPolynomial.ext _ _ fun γ => ?_, fun f => ?_⟩
  · obtain ⟨β, rfl⟩ := idealIdentityIdentity_13 γ
    rw [p, coeff_C_mul, div_mul_eq_mul_div, eq_div_iff t1]
    linear_combination -(u β)
  · rw [(aevalEqSpan rk (fun j => V.smul_mem (c j) (mG j)) (fun j => mul_ne_zero (c0 j) t0) fun j l => by
      rw [coeff_smul, e, smul_eq_mul, mul_ite, mul_zero]).1]
    exact mem f
end ProjectiveVarieties
