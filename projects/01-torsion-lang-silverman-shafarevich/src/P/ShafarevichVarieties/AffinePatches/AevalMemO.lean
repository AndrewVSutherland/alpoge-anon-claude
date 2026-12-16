import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData

set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.OfMapIsHomogeneousTheory

section
variable {σ : DepTauCardDepData} {k E L A A₀ J J' : Type} [Field k] [Field E] [Field L] [Algebra k L] [Algebra E L] [CommRing A] [CommRing A₀] {a b p : ℕ}
  {v : A →+* E} {G' : J' → AddSubmonoidSubmoduleCarrier σ.N' A} {P : GenData σ A} {γ : singleIdentityLeD σ.N σ.n a E} {l₀ : Fin σ.N} {S₀ : Fin σ.n → Fin σ.N}
  {x : Fin σ.r → Fin σ.N → L} {D : Fin p ⊕ Fin σ.r × Fin σ.n → Derivation k L L} {ω : L} {z : Fin σ.N' → L}

theorem aevalEqEval_52 {N : ℕ} (v : A →+* E) (z : Fin N → L) (f : AddSubmonoidSubmoduleCarrier N A) : aeval z (map v f) = eval₂ ((algebraMap E L).comp v) z f := by
  rw [aeval_def, eval₂_map]

variable (pa : DerivationPropsData b (toAffinePoint v G') (P.toAffinePoint v) γ l₀ S₀ x D ω z)
include pa

theorem isHomogeneousIdentity_9 (inj : Function.Injective v) (β : Fin σ.q) : (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
    ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e :=
  ⟨.of_map inj (pa.hom β).1, .of_map inj (pa.hom β).2.1, fun i => ⟨map_injective _ inj ((pa.hom β).2.2 i).1, fun j => .of_map inj (((pa.hom β).2.2 i).2 j)⟩⟩

theorem evalEqZero_74 [IsDomain A] [Fintype J'] (valuationBound_4 : CardFilterCardCondition) (inj : Function.Injective v) {c : ℕ} (smImpl : SubringGenCondition_2 c G') (φ : A →+* ℂ) (w : Fin σ.N' → ℂ)
    (on : subringInProof_3 (gen G') φ w) (f : AddSubmonoidSubmoduleCarrier σ.N' A) (d : ℕ) (h : f.IsHomogeneous d) (e : eval₂ ((algebraMap E L).comp v) z f = 0) : eval₂ φ w f = 0 :=
  valuationBound_4 σ.N' c A E J' v G' f inj smImpl ((pa.specIdentity.2 _ d (h.map _)).2 ((aevalEqEval_52 v z f).trans e)) ℂ φ w on

theorem evalIdentity_258 (β : Fin σ.q) (i : Fin σ.r) (s : Fin σ.N) : ((x i (σ.l β i))⁻¹ • x i) s =
    eval₂ ((algebraMap E L).comp v) z (P.ψ β i s) / eval₂ ((algebraMap E L).comp v) z (P.h β) := by
  rw [← (pa.val β).2.1 i, ← eval₂_map, ← eval₂_map]
  rfl

theorem evalEqAeval_25 {v₀ : A₀ →+* E} {γ₀ : singleIdentityLeD σ.N σ.n a A₀} (hγ : ∀ l S, map v₀ (γ₀ l S) = γ l S) (β : Fin σ.q) (l' : Fin σ.r → Fin σ.N)
    (h : ∀ i, ((x i (σ.l β i))⁻¹ • x i) (l' i) ≠ 0) :
    (eval₂ ((algebraMap E L).comp v) z (P.u β) / eval₂ ((algebraMap E L).comp v) z (P.h β)) ^ a *
      ∏ i, eval₂ ((algebraMap E L).comp v₀) ((x i (σ.l β i))⁻¹ • x i) (gam γ₀ (σ.l β i) (σ.S β i)) / ((x i (σ.l β i))⁻¹ • x i) (l' i) ^ b =
        ω ^ a * ∏ i, aeval (x i) (gam γ l₀ S₀) / x i (l' i) ^ b := by
  have gLePow : (aeval z (map v (P.u β)) / aeval z (map v (P.h β))) ^ a * _ = _ := (pa.val β).2.2.2
  have e : ∀ i, aeval ((P.toAffinePoint v).mvPolynomialEqAeval (algebraMap E L) β z i) (gam γ (σ.l β i) (σ.S β i)) =
      eval₂ ((algebraMap E L).comp v₀) ((x i (σ.l β i))⁻¹ • x i) (gam γ₀ (σ.l β i) (σ.S β i)) := fun i => by
    rw [(pa.val β).2.1 i, gam, gam, ← hγ, aevalEqEval_52]
  rw [aevalEqEval_52, aevalEqEval_52, Finset.prod_congr rfl fun i _ => e i] at gLePow
  rw [Finset.prod_div_distrib, ← mul_div_assoc, gLePow, mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_div, ← mul_pow, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (inv_eq_zero.not.1 (left_ne_zero_of_mul (h i)))]

end

theorem mvPolynomialIdentity_12 {k E : Type} [Field k] [Field E] [Algebra k E] {m : ℕ} {y : Fin m → E} {A₀ A : Subalgebra k E} (g : A₀ = Algebra.adjoin k (Set.range y))
    {y₁ : Fin m → A} (hy : ∀ i, (y₁ i : E) = y i) : ∃ ι : A₀ →+* A, (A.val : A →+* E).comp ι = A₀.val ∧ ∀ c, ∃ F : MvPolynomial (Fin m) k, ι c = aeval y₁ F := by
  have le : A₀ ≤ A := g.le.trans (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; rw [← hy i]; exact (y₁ i).2))
  refine ⟨Subalgebra.inclusion le, RingHom.ext fun _ => rfl, fun c => ?_⟩
  obtain ⟨F, hF⟩ := (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval k y).le (g.le c.2))
  refine ⟨F, Subtype.ext (hF.symm.trans ?_)⟩
  rw [← funext hy]
  exact (comp_aeval_apply _ A.val F).symm

theorem aevalMemO_6 {k E L J : Type} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L] {N n a r m b κ p : ℕ}
    {τ : Fin p → E} {y : Fin m → E} {G : J → AddSubmonoidSubmoduleCarrier N E} {γ : singleIdentityLeD N n a E} {l : Fin N} {S : Fin n → Fin N} {x : Fin r → Fin N → L}
    {D : Fin p ⊕ Fin r × Fin n → Derivation k L L} {ω : L} (mvPolynomialInProof_4 : DerivationIntermediateFieldPropsData b κ τ y G γ l S x D ω) {A₀ : Subalgebra k E}
    (g : A₀ = Algebra.adjoin k (Set.range y)) (t : Fin r → L) (l' : Fin r → Fin N) (O : ValuationSubring L)
    (hc : ∀ c, (algebraMap E L).comp (A₀.val : A₀ →+* E) c ∈ O) (hx : ∀ i, (t i • x i) (l' i) ≠ 0 ∧ ∀ q, (t i • x i) q / (t i • x i) (l' i) ∈ O) :
    ω ^ a * ∏ i, aeval (x i) (gam γ l S) / x i (l' i) ^ b ∈ O := by
  refine mvPolynomialInProof_4.int O l' (fun c => ?_) (fun i => hc ⟨y i, g.ge (Algebra.subset_adjoin ⟨i, rfl⟩)⟩) fun i => ⟨right_ne_zero_of_mul (hx i).1, fun s => ?_⟩
  · rw [IsScalarTower.algebraMap_apply k E L]
    exact hc (algebraMap k A₀ c)
  · rw [← mul_div_mul_left _ _ (left_ne_zero_of_mul (hx i).1)]
    exact (hx i).2 s

end ProjectiveVarieties.OfMapIsHomogeneousTheory
