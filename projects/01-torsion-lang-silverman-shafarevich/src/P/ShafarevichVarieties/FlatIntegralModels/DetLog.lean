import P.ShafarevichVarieties.AlternantForms.Flat

set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties.W.hMap_51

section
variable {R k : Type} [CommRing R] [Field k] (ev : R →+* k)

def detLog (J : Ideal R) : Ideal R where
  carrier := {f | ∃ h, ev h ≠ 0 ∧ h * f ∈ J}
  add_mem' := fun {f g} ⟨h, a, b⟩ ⟨h', a', b'⟩ => ⟨h * h', by rw [map_mul]; exact mul_ne_zero a a', by
    rw [show h * h' * (f + g) = h' * (h * f) + h * (h' * g) by ring]
    exact J.add_mem (J.mul_mem_left _ b) (J.mul_mem_left _ b')⟩
  zero_mem' := ⟨1, by simp, by simp⟩
  smul_mem' := fun c f ⟨h, a, b⟩ => ⟨h, a, by rw [smul_eq_mul, mul_left_comm]; exact J.mul_mem_left _ b⟩

theorem bLeDetLog (J : Ideal R) : J ≤ detLog ev J := fun f m => ⟨1, by simp, by simpa using m⟩

theorem toExtLeMatrix [IsNoetherianRing R] (J : Ideal R) (π : R) (z : ev π = 0) (reg : ∀ f, π * f ∈ detLog ev J → f ∈ detLog ev J) (g f : R) :
    f ∉ detLog ev J → f * g ∈ detLog ev J → ∃ f₀ ∉ detLog ev (Ideal.span {π} ⊔ J), f₀ * g ∈ detLog ev J := by
  induction f using (InvImage.wf (fun f => detLog ev (Ideal.span {f} ⊔ J)) (wellFounded_gt (α := Ideal R))).induction with
  | _ f ih =>
  intro n fg
  by_cases m : f ∈ detLog ev (Ideal.span {π} ⊔ J)
  swap
  · exact ⟨f, m, fg⟩
  obtain ⟨h, h0, m⟩ := m
  obtain ⟨f₁, j, hj, e⟩ := Ideal.mem_span_singleton_sup.1 m
  have n₁ : f₁ ∉ detLog ev J := fun ⟨h', h0Impl, m'⟩ => n ⟨h' * h, by rw [map_mul]; exact mul_ne_zero h0Impl h0, by
    rw [show h' * h * f = π * (h' * f₁) + h' * j by linear_combination (-h') * e]
    exact J.add_mem (J.mul_mem_left _ m') (J.mul_mem_left _ hj)⟩
  refine ih f₁ (SetLike.lt_iff_le_and_exists.2 ⟨fun y ⟨h', h0Impl, m'⟩ => ?_, f₁, bLeDetLog ev _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)),
    fun ⟨h', h0Impl, m'⟩ => ?_⟩) n₁ (reg _ ?_)
  · obtain ⟨a, b, hb, e'⟩ := Ideal.mem_span_singleton_sup.1 m'
    exact ⟨h * h', by rw [map_mul]; exact mul_ne_zero h0 h0Impl, Ideal.mem_span_singleton_sup.2
      ⟨a * π, a * j + h * b, J.add_mem (J.mul_mem_left _ hj) (J.mul_mem_left _ hb), by linear_combination a * e + h * e'⟩⟩
  · obtain ⟨a, b, hb, e'⟩ := Ideal.mem_span_singleton_sup.1 m'
    refine n₁ ⟨h * h' - a * π, by rw [map_sub, map_mul, map_mul, z, mul_zero, sub_zero]; exact mul_ne_zero h0 h0Impl, ?_⟩
    rw [show (h * h' - a * π) * f₁ = a * j + h * b by linear_combination (-h) * e' - a * e]
    exact J.add_mem (J.mul_mem_left _ hj) (J.mul_mem_left _ hb)
  · rw [show π * (f₁ * g) = h * (f * g) - g * j by linear_combination g * e]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ fg) (bLeDetLog ev J (J.mul_mem_left _ hj))

end

variable {N c : ℕ} {A F k : Type} [CommRing A] [Field F] [Field k] {κ : Fin c → Fin N} {x : Fin N → k}

theorem detIdentity_2 (gb : SubringGenCondition) (fb : IdealAlgebraMapCondition) (lp : EvalIdealCondition) [Algebra F k] (G : Fin c → AddSubmonoidSubmoduleCarrier N F) (h : ∀ j, eval₂ (algebraMap F k) x (G j) = 0)
    (n : eval₂ (algebraMap F k) x (adjugateEqPerm G id κ) ≠ 0) (f g : AddSubmonoidSubmoduleCarrier N F) (m : f * g ∈ detLog (eval₂Hom (algebraMap F k) x) (gen G)) :
    f ∈ detLog (eval₂Hom (algebraMap F k) x) (gen G) ∨ g ∈ detLog (eval₂Hom (algebraMap F k) x) (gen G) := by
  obtain ⟨e1, e2, -⟩ := (gb N F _ G).2.2.2 k (algebraMap F k)
  obtain ⟨P, p, hP⟩ := lp N c k (toAffinePoint (algebraMap F k) G) κ x (fun j => (eval_map _ _ _).trans (h j)) (by rw [e2, eval_map]; exact n)
  have totalDegreeIffEval : ∀ f, map (algebraMap F k) f ∈ P → f ∈ detLog (eval₂Hom (algebraMap F k) x) (gen G) := fun f m => by
    obtain ⟨u, u0, m⟩ := (hP _).1 m
    obtain ⟨π, hπ⟩ := T2Impl.evalNeZero_7 (K := F) x u u0
    obtain ⟨v, a, b⟩ := (fb N F k (gen G)).2.2 Unit Unit (fun _ _ => f) (fun _ => u) π fun _ => by
      rw [Fintype.sum_unique, mul_comm, ← e1]; exact m
    have := b ()
    rw [Fintype.sum_unique, mul_comm] at this
    exact ⟨v default, hπ _ (a _), this⟩
  obtain ⟨u, u0, m⟩ := m
  refine (p.mem_or_mem ((hP _).2 ⟨map (algebraMap F k) u, by rw [eval_map]; exact u0, ?_⟩)).imp (totalDegreeIffEval f) (totalDegreeIffEval g)
  rw [← map_mul, ← map_mul, e1]
  exact Ideal.mem_map_of_mem _ m

section
variable {ρ : A →+* F} (fr : ∀ y, ∃ a b, ρ b ≠ 0 ∧ ρ a = ρ b * y)
include fr

theorem valuationEqAeval (h : AddSubmonoidSubmoduleCarrier N F) : ∃ a g, ρ a ≠ 0 ∧ map ρ g = C (ρ a) * h := by
  induction h using MvPolynomial.induction_on with
  | C y => obtain ⟨a, b, n, e⟩ := fr y; exact ⟨b, C a, n, by rw [map_C, e, C_mul]⟩
  | add f f' p q =>
    obtain ⟨a, g, n, e⟩ := p
    obtain ⟨a', g', n', e'⟩ := q
    exact ⟨a * a', C a' * g + C a * g', by rw [map_mul]; exact mul_ne_zero n n', by simp only [map_add, map_mul, map_C, e, e']; ring⟩
  | mul_X f i p => obtain ⟨a, g, n, e⟩ := p; exact ⟨a, g * X i, n, by rw [map_mul, map_X, e, mul_assoc]⟩

theorem genNeMul {J : Type} (G : J → AddSubmonoidSubmoduleCarrier N A) (h : AddSubmonoidSubmoduleCarrier N F) (m : h ∈ gen (toAffinePoint ρ G)) : ∃ a, ∃ g ∈ gen G, ρ a ≠ 0 ∧ map ρ g = C (ρ a) * h := by
  induction m using Submodule.span_induction with
  | mem y m => obtain ⟨j, rfl⟩ := m; exact ⟨1, G j, Ideal.subset_span ⟨j, rfl⟩, by simp, by simp [toAffinePoint]⟩
  | zero => exact ⟨1, 0, zero_mem _, by simp, by simp⟩
  | add f f' _ _ p q =>
    obtain ⟨a, g, m, n, e⟩ := p
    obtain ⟨a', g', m', n', e'⟩ := q
    exact ⟨a * a', C a' * g + C a * g', add_mem (Ideal.mul_mem_left _ _ m) (Ideal.mul_mem_left _ _ m'), by rw [map_mul]; exact mul_ne_zero n n',
      by simp only [map_add, map_mul, map_C, e, e']; ring⟩
  | smul u f _ p =>
    obtain ⟨a, g, m, n, e⟩ := p
    obtain ⟨a', g', n', e'⟩ := valuationEqAeval fr u
    exact ⟨a * a', g' * g, Ideal.mul_mem_left _ _ m, by rw [map_mul]; exact mul_ne_zero n n', by simp only [map_mul, e, e', smul_eq_mul]; ring⟩

theorem detLogIff [Algebra F k] {J : Type} (G : J → AddSubmonoidSubmoduleCarrier N A) (f : AddSubmonoidSubmoduleCarrier N A) : map ρ f ∈ detLog (eval₂Hom (algebraMap F k) x) (gen (toAffinePoint ρ G)) ↔
    f ∈ detLog (eval₂Hom ((algebraMap F k).comp ρ) x) (RingHom.ker (map ρ : AddSubmonoidSubmoduleCarrier N A →+* AddSubmonoidSubmoduleCarrier N F) ⊔ gen G) := by
  refine ⟨fun ⟨u, u0, m⟩ => ?_, fun ⟨u, u0, m⟩ => ⟨map ρ u, by rw [eval₂Hom_map_hom]; exact u0, ?_⟩⟩
  · obtain ⟨a, g, hg, n, e⟩ := genNeMul fr G _ m
    obtain ⟨a', v, n', e'⟩ := valuationEqAeval fr u
    refine ⟨C a * v, ?_, Submodule.mem_sup.2 ⟨C a * v * f - C a' * g, ?_, C a' * g, Ideal.mul_mem_left _ _ hg, sub_add_cancel _ _⟩⟩
    · rw [← eval₂Hom_map_hom, map_mul, map_C, e', map_mul, map_mul, eval₂Hom_C, eval₂Hom_C]
      exact mul_ne_zero ((map_ne_zero _).2 n) (mul_ne_zero ((map_ne_zero _).2 n') u0)
    · simp only [RingHom.mem_ker, map_sub, map_mul, map_C, e, e']
      ring
  · rw [← map_mul]
    exact (sup_le (Ideal.comap_mono bot_le) (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Ideal.subset_span ⟨j, rfl⟩)) :
      _ ≤ (gen (toAffinePoint ρ G)).comap (map ρ)) m

end

theorem funcGtCardIdentity [IsDomain A] (φ : A →+* k) (G : Fin c → AddSubmonoidSubmoduleCarrier N A) (n : eval₂ φ x (adjugateEqPerm G id κ) ≠ 0) {u : A} (u0 : u ≠ 0) (f : AddSubmonoidSubmoduleCarrier N A)
    (m : C u * f ∈ detLog (eval₂Hom φ x) (gen G)) : f ∈ detLog (eval₂Hom φ x) (gen G) := by
  have inj : Function.Injective κ := fun i j e => by_contra fun q => n (by
    have z : adjugateEqPerm G id κ = 0 := Matrix.det_zero_of_column_eq q fun l => congrArg (pderiv · (G l)) e
    rw [z, eval₂_zero])
  obtain ⟨h, h0, m⟩ := m
  obtain ⟨r, hr⟩ : ∃ r : AddSubmonoidSubmoduleCarrier N A ⧸ Ideal.span (Set.range G), r = Ideal.Quotient.mk _ (adjugateEqPerm G id κ) := ⟨_, rfl⟩
  have := T2Impl.flat G inj r hr
  have z : algebraMap _ (Localization.Away r) (Ideal.Quotient.mk (Ideal.span (Set.range G)) (h * f)) = 0 := by
    refine (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Localization.Away r) (mem_nonZeroDivisors_of_ne_zero u0)).right_eq_zero_of_smul ?_
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A (AddSubmonoidSubmoduleCarrier N A ⧸ Ideal.span (Set.range G)), ← map_mul]
    refine (congrArg _ (Eq.trans (map_mul (Ideal.Quotient.mk _) (C u) (h * f)).symm (Ideal.Quotient.eq_zero_iff_mem.2 ?_))).trans (map_zero _)
    rw [mul_left_comm]
    exact m
  obtain ⟨⟨_, e, rfl⟩, b⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers r) _ _).1 z
  refine ⟨adjugateEqPerm G id κ ^ e * h, by rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ n) h0, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
  rw [mul_assoc, map_mul, map_pow]
  exact hr ▸ b

theorem rangeEqIdeal (gb : SubringGenCondition) (fb : IdealAlgebraMapCondition) (lp : EvalIdealCondition) [IsDomain A] [IsPrincipalIdealRing A] (φ : A →+* k) (G : Fin c → AddSubmonoidSubmoduleCarrier N A)
    (h : ∀ j, eval₂ φ x (G j) = 0) (n : eval₂ φ x (adjugateEqPerm G id κ) ≠ 0) :
    (detLog (eval₂Hom φ x) (gen G)).IsPrime ∧ ∀ u, C u ∈ detLog (eval₂Hom φ x) (gen G) → u = 0 := by
  have one : 1 ∉ detLog (eval₂Hom φ x) (gen G) := fun ⟨u, u0, m⟩ =>
    u0 ((Ideal.span_le (I := RingHom.ker (eval₂Hom φ x))).2 (Set.range_subset_iff.2 h) (mul_one u ▸ m))
  refine ⟨⟨(Ideal.ne_top_iff_one _).2 one, fun {f g} m => ?_⟩, fun u m => by_contra fun u0 => one (funcGtCardIdentity φ G n u0 1 (by rwa [mul_one]))⟩
  obtain ⟨F, ρ, e, fr⟩ : ∃ (F : Subfield k) (ρ : A →+* F), (algebraMap F k).comp ρ = φ ∧ ∀ y, ∃ a b, ρ b ≠ 0 ∧ ρ a = ρ b * y := by
    refine ⟨Subfield.closure (φ.range : Set k), φ.codRestrict _ fun a => Subfield.subset_closure ⟨a, rfl⟩, rfl, fun ⟨y, m⟩ => ?_⟩
    obtain ⟨_, p, _, q, rfl⟩ := Subfield.mem_closure_iff.1 m
    rw [Subring.closure_eq] at p q
    obtain ⟨a, rfl⟩ := p
    obtain ⟨b, rfl⟩ := q
    by_cases z : φ b = 0
    · exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, map_zero, one_mul]; exact Subtype.ext (show (0 : k) = φ a / φ b by rw [z, div_zero])⟩
    · exact ⟨a, b, fun q => z (congrArg Subtype.val q), Subtype.ext (mul_div_cancel₀ _ z).symm⟩
  subst e
  obtain ⟨π, hπ⟩ := (IsPrincipalIdealRing.principal (RingHom.ker ρ)).principal
  have kroneckerMapEqTrace : RingHom.ker (map ρ : AddSubmonoidSubmoduleCarrier N A →+* AddSubmonoidSubmoduleCarrier N F) = Ideal.span {C π} := by
    rw [ker_map, hπ, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton]
  have pr : ∀ f g, f * g ∈ detLog (eval₂Hom ((algebraMap F k).comp ρ) x) (gen G) → f ∈ detLog (eval₂Hom ((algebraMap F k).comp ρ) x) (Ideal.span {C π} ⊔ gen G) ∨
      g ∈ detLog (eval₂Hom ((algebraMap F k).comp ρ) x) (Ideal.span {C π} ⊔ gen G) := fun f g ⟨u, u0, m⟩ => by
    rw [← kroneckerMapEqTrace, ← detLogIff fr, ← detLogIff fr]
    refine detIdentity_2 gb fb lp (κ := κ) (toAffinePoint ρ G) (fun j => (eval₂_map _ _ _ _).trans (h j)) (by rw [((gb N A _ G).2.2.2 F ρ).2.1, eval₂_map]; exact n) _ _ ?_
    rw [← map_mul, detLogIff fr]
    exact ⟨u, u0, Ideal.mem_sup_right m⟩
  by_cases z : π = 0
  · simpa [z] using pr f g m
  have z' : eval₂Hom ((algebraMap F k).comp ρ) x (C π) = 0 := by
    rw [eval₂Hom_C, RingHom.comp_apply, show ρ π = 0 from hπ.ge (Submodule.mem_span_singleton_self π), map_zero]
  by_contra! q
  obtain ⟨f₀, a, b⟩ := toExtLeMatrix _ _ _ z' (funcGtCardIdentity _ G n z) g f q.1 m
  obtain ⟨g₀, a', b'⟩ := toExtLeMatrix _ _ _ z' (funcGtCardIdentity _ G n z) f₀ g q.2 (mul_comm f₀ g ▸ b)
  exact (pr _ _ b').elim a' a

end ProjectiveVarieties.W.hMap_51
