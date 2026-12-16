module
public import P.EllipticGaloisImages.TorsionQExpansions.DetDetIdentityCondition
public import P.EllipticGaloisImages.TorsionQExpansions.PrimeZModCondition
public import P.EllipticGaloisImages.TorsionQExpansions.PolynomialGt

@[expose] public section

namespace Corollaries.GenElimCondition

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section inclInProof_3

variable {p : ℕ}

private theorem negNegMul {A : ℕ} {F : ℍ → ℂ} {φ : ℕ → ℂ}
    (h : SummableExpCondition p A F φ) : SummableExpCondition p A (-F) (-φ) := by
  refine ⟨h.1.neg, fun τ => ?_⟩
  simpa [neg_mul, mul_neg] using (h.2 τ).neg

private theorem mdifferentiableConstHasSumSingleGt_2 (r : ℂ) (φ : ℕ → ℂ) (h0 : φ 0 = r)
    (h : ∀ n, n ≠ 0 → φ n = 0) : SummableExpCondition p 0 (fun _ => r) φ := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  have := hasSum_single (f := fun n => φ n * Function.Periodic.qParam p τ ^ n) 0
    (fun b hb => by simp [h b hb])
  simpa [h0] using this

private theorem fIdentity_23 {A : ℕ} {F F' : ℍ → ℂ} {φ : ℕ → ℂ}
    (h : SummableExpCondition p A F φ) (h' : SummableExpCondition p A F' φ) : F = F' := by
  funext τ
  exact mul_left_cancel₀ (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _))
    ((h.2 τ).unique (h'.2 τ))

variable [Fact (1 < p)]

private theorem addGtSubring {A : ℕ} {F : ℍ → ℂ} {c : ℕ → subringInProof_6 p}
    (h : SummableExpCondition p A F fun k => (c k : ℂ)) (B : ℕ) :
    SummableExpCondition p (A + B) F
      fun k => ((if B ≤ k then c (k - B) else 0 : subringInProof_6 p) : ℂ) := by
  have : NeZero p := ⟨(outInProof p).ne_zero⟩
  have e : (fun k => ((if B ≤ k then c (k - B) else 0 : subringInProof_6 p) : ℂ)) =
      fun n => if B ≤ n then (c (n - B) : ℂ) else 0 := by
    funext k
    split_ifs <;> simp
  rw [e]
  exact h.shift B

variable (σ : subringInProof_6 p ≃+* subringInProof_6 p)

private theorem addGtSub_2 {A : ℕ} {F : ℍ → ℂ} {c : ℕ → subringInProof_6 p}
    (h : SummableExpCondition p A F fun k => (σ (c k) : ℂ)) (B : ℕ) :
    SummableExpCondition p (A + B) F fun k => (σ (if B ≤ k then c (k - B) else 0) : ℂ) := by
  have e : (fun k => (σ (if B ≤ k then c (k - B) else 0) : ℂ)) =
      fun k => ((if B ≤ k then σ (c (k - B)) else 0 : subringInProof_6 p) : ℂ) := by
    funext k
    split_ifs <;> simp
  rw [e]
  exact addGtSubring (c := fun k => σ (c k)) h B

private def subringInProof_145 : Set ((ℍ → ℂ) × (ℍ → ℂ)) :=
  {x | ∃ (A : ℕ) (c : ℕ → subringInProof_6 p), SummableExpCondition p A x.1 (fun k => (c k : ℂ)) ∧
    SummableExpCondition p A x.2 fun k => (σ (c k) : ℂ)}

private theorem subringGt_6 {A : ℕ} {x : (ℍ → ℂ) × (ℍ → ℂ)} {c : ℕ → subringInProof_6 p}
    (h₁ : SummableExpCondition p A x.1 fun k => (c k : ℂ))
    (h₂ : SummableExpCondition p A x.2 fun k => (σ (c k) : ℂ)) (B : ℕ) :
    ∃ c' : ℕ → subringInProof_6 p, SummableExpCondition p (A + B) x.1 (fun k => (c' k : ℂ)) ∧
      SummableExpCondition p (A + B) x.2 fun k => (σ (c' k) : ℂ) :=
  ⟨_, addGtSubring h₁ B, addGtSub_2 σ h₂ B⟩

private theorem subringMembership_21 (r : subringInProof_6 p) :
    ((fun _ => (r : ℂ)), (fun _ => (σ r : ℂ))) ∈ subringInProof_145 σ := by
  refine ⟨0, fun n => if n = 0 then r else 0, ?_, ?_⟩
  · exact mdifferentiableConstHasSumSingleGt_2 _ _ (by simp) (fun n hn => by simp [hn])
  · exact mdifferentiableConstHasSumSingleGt_2 _ _ (by simp) (fun n hn => by simp [hn])

private def subringInProof_163 : Subring ((ℍ → ℂ) × (ℍ → ℂ)) where
  carrier := subringInProof_145 σ
  mul_mem' := by
    have : NeZero p := ⟨(outInProof p).ne_zero⟩
    rintro x y ⟨A, c, hx₁, hx₂⟩ ⟨B, d, hy₁, hy₂⟩
    refine ⟨A + B, fun n => ∑ i ∈ Finset.range (n + 1), c i * d (n - i), ?_, ?_⟩
    · convert hx₁.mul hy₁ using 1
      funext n
      simp
    · convert hx₂.mul hy₂ using 1
      funext n
      simp
  one_mem' := by
    have := subringMembership_21 σ 1
    simp only [map_one, OneMemClass.coe_one] at this
    exact this
  add_mem' := by
    have : NeZero p := ⟨(outInProof p).ne_zero⟩
    rintro x y ⟨A, c, hx₁, hx₂⟩ ⟨B, d, hy₁, hy₂⟩
    obtain ⟨c', hc₁, hc₂⟩ := subringGt_6 σ hx₁ hx₂ B
    obtain ⟨d', hd₁, hd₂⟩ := subringGt_6 σ hy₁ hy₂ A
    rw [Nat.add_comm B A] at hd₁ hd₂
    refine ⟨A + B, c' + d', ?_, ?_⟩
    · convert hc₁.add hd₁ using 1
    · convert hc₂.add hd₂ using 1
      funext n
      simp
  zero_mem' := by
    have := subringMembership_21 σ 0
    simp only [map_zero, ZeroMemClass.coe_zero] at this
    exact this
  neg_mem' := by
    rintro x ⟨A, c, hx₁, hx₂⟩
    refine ⟨A, -c, ?_, ?_⟩
    · convert negNegMul hx₁ using 1
    · convert negNegMul hx₂ using 1
      funext n
      simp

private theorem neZeroOutEq {x y : (ℍ → ℂ) × (ℍ → ℂ)} (hx : x ∈ subringInProof_145 σ)
    (hy : y ∈ subringInProof_145 σ) (h : x.1 = y.1) : x.2 = y.2 := by
  have : NeZero p := ⟨(outInProof p).ne_zero⟩
  obtain ⟨A, c, hx₁, hx₂⟩ := hx
  obtain ⟨B, d, hy₁, hy₂⟩ := hy
  obtain ⟨c', hc₁, hc₂⟩ := subringGt_6 σ hx₁ hx₂ B
  obtain ⟨d', hd₁, hd₂⟩ := subringGt_6 σ hy₁ hy₂ A
  rw [Nat.add_comm B A] at hd₁ hd₂
  rw [h] at hc₁
  have e := hc₁.isomorphicImpl hd₁
  have e' : c' = d' := funext fun k => Subtype.ext (by simpa using congrFun e k)
  subst e'
  exact fIdentity_23 hc₂ hd₂

end inclInProof_3

private theorem mvPolynomialIdentity_139 (formalMultilinearSeries_3 : CorollariesCondition_7) {p : ℕ} [Fact (1 < p)]
    {ι : Type} [Fintype ι] (f : ι → ℍ → ℂ) (β : ι → ℕ → subringInProof_6 p) (M : ℕ)
    (hf : ∀ a, SummableExpCondition p M (f a) fun k => (β a k : ℂ))
    (σ : subringInProof_6 p ≃+* subringInProof_6 p) (l : ι ≃ ι) (hl : ∀ a k, σ (β a k) = β (l a) k)
    (S : Finset (Equiv.Perm ι)) (H : MvPolynomial (Option ι) (Polynomial (subringInProof_6 p)))
    (hH : ∀ τ : ℍ, ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
        MvPolynomial.C (f (e a) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom (subringInProof_6 p).subtype (modularFormDiscriminant τ)) H)
    (τ : ℍ) :
    ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
        MvPolynomial.C (f (l (e a)) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom (subringInProof_6 p).subtype (modularFormDiscriminant τ))
        (MvPolynomial.map
          (Polynomial.mapRingHom (σ : subringInProof_6 p →+* subringInProof_6 p)) H) := by
  let G := subringInProof_163 σ
  let F : ι → G := fun b => ⟨(f b, f (l b)), M, β b, hf b, by simpa only [hl] using hf (l b)⟩
  let Q : MvPolynomial (Option ι) G :=
    ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (F (e a)))
  let ψ₁ : ℍ → G →+* ℂ := fun t => ((Pi.evalRingHom (fun _ : ℍ => ℂ) t).comp
    (RingHom.fst (ℍ → ℂ) (ℍ → ℂ))).comp G.subtype
  let ψ₂ : ℍ → G →+* ℂ := fun t => ((Pi.evalRingHom (fun _ : ℍ => ℂ) t).comp
    (RingHom.snd (ℍ → ℂ) (ℍ → ℂ))).comp G.subtype
  have h₁ : ∀ t, MvPolynomial.map (ψ₁ t) Q = ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (e a) t)) := by
    intro t
    simp [Q, map_prod, MvPolynomial.map_X, MvPolynomial.map_C, ψ₁, F]
  have h₂ : MvPolynomial.map (ψ₂ τ) Q = ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (l (e a)) τ)) := by
    simp [Q, map_prod, MvPolynomial.map_X, MvPolynomial.map_C, ψ₂, F]
  rw [← h₂]
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  have hx : (Q.coeff m : (ℍ → ℂ) × (ℍ → ℂ)).1 =
      fun t => Polynomial.aeval (modularFormDiscriminant t) (H.coeff m) := by
    funext t
    have := congrArg (fun P : MvPolynomial (Option ι) ℂ => P.coeff m) ((h₁ t).trans (hH t))
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at this
    exact this
  obtain ⟨A, c, hc₁, hc₂⟩ := (Q.coeff m).2
  rw [hx] at hc₁
  have hy : ((fun t => Polynomial.aeval (modularFormDiscriminant t) (H.coeff m)),
      fun t => Polynomial.aeval (modularFormDiscriminant t) ((H.coeff m).map
        (σ : subringInProof_6 p →+* subringInProof_6 p))) ∈ subringInProof_145 σ :=
    ⟨A, c, hc₁, polynomialGt_2 formalMultilinearSeries_3 _ A c hc₁ σ⟩
  have := neZeroOutEq σ (Q.coeff m).2 hy hx
  exact congrFun this τ

private theorem existsInclSubring (formalMultilinearSeries_3 : CorollariesCondition_7) {p : ℕ} [Fact (1 < p)]
    {ι : Type} [Fintype ι] (f : ι → ℍ → ℂ) (β : ι → ℕ → subringInProof_6 p) (M : ℕ)
    (hf : ∀ a, SummableExpCondition p M (f a) fun k => (β a k : ℂ))
    (σ : subringInProof_6 p ≃+* subringInProof_6 p) (l : ι ≃ ι) (hl : ∀ a k, σ (β a k) = β (l a) k)
    (E : Subfield ℂ) (hE : ∀ x ∈ subringInProof_6 p, x ∈ E) (s : E →+* ℂ)
    (hs : ∀ x (hx : x ∈ subringInProof_6 p), s ⟨x, hE x hx⟩ = σ ⟨x, hx⟩)
    (τ₀ τ' : ℍ) (hvImpl : ∀ a, f a τ₀ ∈ E) (hj : modularFormDiscriminant τ₀ ∈ E)
    (hj' : modularFormDiscriminant τ' = s ⟨modularFormDiscriminant τ₀, hj⟩)
    (S : Finset (Equiv.Perm ι)) (hS : 1 ∈ S)
    (H : MvPolynomial (Option ι) (Polynomial (subringInProof_6 p)))
    (hH : ∀ τ : ℍ, ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
        MvPolynomial.C (f (e a) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom (subringInProof_6 p).subtype (modularFormDiscriminant τ)) H) :
    ∃ e ∈ S, ∀ a, s ⟨f (e a) τ₀, hvImpl _⟩ = f (l a) τ' := by
  classical
  have hrel := mvPolynomialIdentity_139 formalMultilinearSeries_3 f β M hf σ l hl S H hH τ'
  let incl : subringInProof_6 p →+* E :=
    (subringInProof_6 p).subtype.codRestrict E fun x => hE x x.2
  let ε : Polynomial (subringInProof_6 p) →+* E := Polynomial.eval₂RingHom incl ⟨modularFormDiscriminant τ₀, hj⟩
  have hε : E.subtype.comp ε = Polynomial.eval₂RingHom (subringInProof_6 p).subtype (modularFormDiscriminant τ₀) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [ε, incl]
      rfl
    · simp [ε]
  have hPolynomialIdentity_3 : s.comp ε = (Polynomial.eval₂RingHom (subringInProof_6 p).subtype (modularFormDiscriminant τ')).comp
      (Polynomial.mapRingHom (σ : subringInProof_6 p →+* subringInProof_6 p)) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_eval₂RingHom,
        Polynomial.coe_mapRingHom, Polynomial.map_C, RingHom.coe_coe, Polynomial.eval₂_C,
        Subring.subtype_apply]
      change s (Polynomial.eval₂ incl _ (Polynomial.C r)) = _
      rw [Polynomial.eval₂_C]
      exact hs r r.2
    · simpa [ε] using hj'.symm
  let MulIdentityMvPolynomialCondition : MvPolynomial (Option ι) E := ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
    MvPolynomial.X (some a) * MvPolynomial.C (⟨f (e a) τ₀, hvImpl _⟩ : E))
  have hpreimageSub : MulIdentityMvPolynomialCondition = MvPolynomial.map ε H := by
    apply MvPolynomial.map_injective E.subtype Subtype.val_injective
    rw [MvPolynomial.map_map, hε, ← hH τ₀]
    simp [MulIdentityMvPolynomialCondition, map_prod, MvPolynomial.map_X, MvPolynomial.map_C]
  have hmainImpl : ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
      MvPolynomial.C (s ⟨f (e a) τ₀, hvImpl _⟩)) = ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (l (e a)) τ')) := by
    rw [hrel, MvPolynomial.map_map, ← hPolynomialIdentity_3, ← MvPolynomial.map_map, ← hpreimageSub]
    simp [MulIdentityMvPolynomialCondition, map_prod, MvPolynomial.map_X, MvPolynomial.map_C]
  let w : Option ι → MvPolynomial ι ℂ := fun o =>
    o.elim (∑ a, MvPolynomial.X a * MvPolynomial.C (f (l a) τ')) MvPolynomial.X
  have hz := congrArg (MvPolynomial.aeval w) hmainImpl
  have hR : MvPolynomial.aeval w (∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (l (e a)) τ'))) = 0 := by
    rw [map_prod]
    refine Finset.prod_eq_zero hS ?_
    simp [w]
  rw [hR, map_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨e, he, hSubringMemDep⟩ := hz
  refine ⟨e, he, fun a => ?_⟩
  have : f (l a) τ' - s ⟨f (e a) τ₀, hvImpl _⟩ = 0 := by
    simpa [w] using congrArg (MvPolynomial.eval fun b => if b = a then (1 : ℂ) else 0) hSubringMemDep
  exact (sub_eq_zero.1 this).symm

theorem existsOfFiniteSubring (withTopInProof_4 : SubringMulActionCondition) (formalMultilinearSeries_3 : CorollariesCondition_7) {p : ℕ} [Fact (1 < p)]
    {ι : Type} [Finite ι] [MulAction SL(2, ℤ) ι] (f : ι → ℍ → ℂ) (β : ι → ℕ → subringInProof_6 p)
    (M : ℕ) (hf : ∀ a, SummableExpCondition p M (f a) fun k => (β a k : ℂ))
    (hinv : ∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ)
    (σ : subringInProof_6 p ≃+* subringInProof_6 p) (l : ι ≃ ι) (hl : ∀ a k, σ (β a k) = β (l a) k)
    (E : Subfield ℂ) (hE : ∀ x ∈ subringInProof_6 p, x ∈ E) (s : E →+* ℂ)
    (hs : ∀ x (hx : x ∈ subringInProof_6 p), s ⟨x, hE x hx⟩ = σ ⟨x, hx⟩)
    (τ₀ τ' : ℍ) (hvImpl : ∀ a, f a τ₀ ∈ E) (hj : modularFormDiscriminant τ₀ ∈ E)
    (hj' : modularFormDiscriminant τ' = s ⟨modularFormDiscriminant τ₀, hj⟩) :
    ∃ g : SL(2, ℤ), ∀ a, s ⟨f (g • a) τ₀, hvImpl _⟩ = f (l a) τ' := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨H, hH⟩ := withTopInProof_4 (subringInProof_6 p) ι p M f (outInProof p).pos
    (fun a => ⟨fun k => (β a k : ℂ), fun k => (β a k).2, hf a⟩) hinv
  obtain ⟨e, he, hSingleIdentityDivisibility⟩ := existsInclSubring formalMultilinearSeries_3 f β M hf σ l hl E hE s hs τ₀ τ' hvImpl hj hj' _
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, fun a => by simp⟩) H hH
  obtain ⟨g, hg⟩ := (Finset.mem_filter.1 he).2
  refine ⟨g, fun a => ?_⟩
  rw [← hSingleIdentityDivisibility a, hg a]

end Corollaries.GenElimCondition
