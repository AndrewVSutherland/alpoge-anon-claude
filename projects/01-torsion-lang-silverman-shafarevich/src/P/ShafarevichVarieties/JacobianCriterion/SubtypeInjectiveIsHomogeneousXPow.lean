import P.ShafarevichVarieties.JacobianCriterion.EtaleCoordinates3

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties.CEqZeroNegAddEqSubTheory
variable {N p : ℕ} {A J : Type} [CommRing A]

def valuationBound (e : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N A) (ξ : Fin p → J → AddSubmonoidSubmoduleCarrier N A) :
    (Fin N × Fin N × Fin N) ⊕ (J × Fin N) → Fin p ⊕ (Fin N × Fin N) → AddSubmonoidSubmoduleCarrier N A
  | .inl _, .inl _ => 0
  | .inl a, .inr b => (if b = (a.1, a.2.1) then X a.2.2 ^ e else 0) - (if b = (a.1, a.2.2) then X a.2.1 ^ e else 0)
  | .inr a, .inl s => -(X a.2 ^ e * ξ s a.1)
  | .inr a, .inr b => if b.2 = a.2 then pderiv b.1 (G a.1) else 0

section
variable (e : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N A) (ξ : Fin p → J → AddSubmonoidSubmoduleCarrier N A)

theorem valuationBoundIdentity_10 {B : Type} [CommRing B] (φ : A →+* B) (a : (Fin N × Fin N × Fin N) ⊕ (J × Fin N))
    (b : Fin p ⊕ (Fin N × Fin N)) : map φ (valuationBound e G ξ a b) = valuationBound e (toAffinePoint φ G) (fun s => toAffinePoint φ (ξ s)) a b := by
  rcases a with a | a <;> rcases b with b | b <;> simp [valuationBound, toAffinePoint, apply_ite (map φ), pderiv_map]

theorem valuationBoundEqInr (g : Fin p ⊕ (Fin N × Fin N) → AddSubmonoidSubmoduleCarrier N A) (i m m' : Fin N) :
    ∑ b, valuationBound e G ξ (.inl (i, m, m')) b * g b = X m' ^ e * g (.inr (i, m)) - X m ^ e * g (.inr (i, m')) := by
  simp only [valuationBound, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add, sub_mul, Finset.sum_sub_distrib, ite_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem valuationBoundEqPderiv (g : Fin p ⊕ (Fin N × Fin N) → AddSubmonoidSubmoduleCarrier N A) (v : Fin p → A) (h : ∀ s, g (.inl s) = C (v s)) (j : J) (m : Fin N) :
    ∑ b, valuationBound e G ξ (.inr (j, m)) b * g b = ∑ i, pderiv i (G j) * g (.inr (i, m)) - X m ^ e * (∑ s, v s • ξ s) j := by
  simp only [valuationBound, Fintype.sum_sum_type, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_apply, Pi.smul_apply, smul_eq_C_mul, h, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
  rw [neg_add_eq_sub]
  exact congrArg _ (Finset.sum_congr rfl fun s _ => by ring)
end

theorem const {f : AddSubmonoidSubmoduleCarrier N A} (h : f.IsHomogeneous 0) : ∃ a, f = C a :=
  ⟨_, totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h.totalDegree_le)⟩

theorem hom {d e : ℕ} {F f : AddSubmonoidSubmoduleCarrier N A} (h : F.IsHomogeneous d) (h' : f.IsHomogeneous (e + 1)) (i : Fin N) :
    (pderiv i F * f).IsHomogeneous (e + d) := by
  rcases d with _ | d
  · obtain ⟨a, rfl⟩ := const h
    rw [pderiv_C, zero_mul]
    exact isHomogeneous_zero _ _ _
  · have := (h.pderiv (i := i)).mul h'
    rwa [show d + 1 - 1 + (e + 1) = e + (d + 1) by omega] at this

theorem existsLogCard (constantCoeffEqAdd : IdealInrBoundCondition) {L : Type} [Field L] {d e₀ : ℕ} {G η : J → AddSubmonoidSubmoduleCarrier N L} (hG : ∀ j, (G j).IsHomogeneous d)
    (hη : ∀ j, (η j).IsHomogeneous d) (reg : IsHomogeneousIsSaturatedCondition e₀ (gen G)) (h : AbsoluteValueCastCondition G η) :
    ∃ f : Fin N → Fin N → AddSubmonoidSubmoduleCarrier N L, (∀ i m, (f i m).IsHomogeneous (e₀ + 1)) ∧
      (∀ i m m', X m' ^ e₀ * f i m - X m ^ e₀ * f i m' ∈ gen G) ∧
      ∀ j m, ∑ i, pderiv i (G j) * f i m - X m ^ e₀ * η j ∈ gen G := by
  obtain ⟨e, g, g1, g2, continuousLinearMapInProof⟩ := h
  obtain ⟨-, s2, -⟩ := constantCoeffEqAdd N L (gen G)
  have a : ∀ i m, ∃ f : AddSubmonoidSubmoduleCarrier N L, f.IsHomogeneous (e₀ + 1) ∧ ∀ l, X m ^ e₀ * g i l - X l ^ e * f ∈ inrBound (gen G) := fun i m => by
    refine (reg (e₀ + 1) (Nat.le_succ _)).2 e (fun l => X m ^ e₀ * g i l) (fun l => ?_) fun l l' => ?_
    · have := (isHomogeneous_X_pow m e₀).mul (g1 i l)
      rwa [show e₀ + (e + 1) = e + (e₀ + 1) by omega] at this
    · have := (inrBound (gen G)).mul_mem_left (X m ^ e₀) (g2 i l l')
      rwa [mul_sub, mul_left_comm, mul_left_comm (X m ^ e₀)] at this
  choose f f1 f2 using a
  have b : ∀ k, ∀ w : AddSubmonoidSubmoduleCarrier N L, w.IsHomogeneous (e₀ + k) → (∀ l, X l ^ e * w ∈ inrBound (gen G)) → w ∈ gen G := fun k w h1 h2 =>
    (reg _ (Nat.le_add_right _ k)).1 w h1 (s2.le (show IsSaturated (inrBound (gen G)) w from fun l => ⟨e, h2 l⟩))
  refine ⟨f, f1, fun i m m' => b (e₀ + 1) _ (((isHomogeneous_X_pow m' e₀).mul (f1 i m)).sub
    ((isHomogeneous_X_pow m e₀).mul (f1 i m'))) fun l => ?_, fun j m => b d _ ((IsHomogeneous.sum _ _ _ fun i _ =>
      hom (hG j) (f1 i m) i).sub ((isHomogeneous_X_pow m e₀).mul (hη j))) fun l => ?_⟩
  · have := Ideal.sub_mem _ (Ideal.mul_mem_left _ (X m ^ e₀) (f2 i m' l)) (Ideal.mul_mem_left _ (X m' ^ e₀) (f2 i m l))
    convert this using 1
    ring
  · have := Ideal.sub_mem _ ((inrBound (gen G)).mul_mem_left (X m ^ e₀) (continuousLinearMapInProof j l))
      (Ideal.sum_mem _ fun i (_ : i ∈ Finset.univ) => Ideal.mul_mem_left _ (pderiv i (G j)) (f2 i m l))
    convert this using 1
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm (pderiv _ (G j))]
    ring

theorem algebraMapGt (constantCoeffEqAdd : IdealInrBoundCondition) (gb : SubringGenCondition) (topIdentity_2 : IsDomainIsHomogeneousCondition) (coeffIffRange : CoeffEvalCondition) [IsDomain A] [CharZero A] [Fintype J] {d : ℕ}
    {E : Type} [Field E] (ι : A →+* E) (inj : Function.Injective ι) (G : J → AddSubmonoidSubmoduleCarrier N A) (ξ : Fin p → J → AddSubmonoidSubmoduleCarrier N A)
    (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ i j, (ξ i j).IsHomogeneous d)
    (h : ∀ v : Fin p → E, AbsoluteValueCastCondition (toAffinePoint ι G) (∑ i, v i • toAffinePoint ι (ξ i)) → v = 0) :
    ProjectiveVarietiesCondition_14 A fun L _ φ => ∀ v : Fin p → L, AbsoluteValueCastCondition (toAffinePoint φ G) (∑ i, v i • toAffinePoint φ (ξ i)) → v = 0 := by
  obtain ⟨e, u, u0, hu⟩ := coeffIffRange N A J G (fun _ => d) hG
  obtain ⟨q, z, z1Impl, u', hHuIdentity, hu'⟩ := topIdentity_2 N A J _ _ G (fun _ => d) (valuationBound e G ξ) (Sum.elim (fun _ => 0) fun _ => e + 1) hG
  have z0 : ∀ t s, z t (.inl s) = 0 := fun t s => by
    have m : ∀ a, ∑ b, valuationBound e (toAffinePoint ι G) (fun s => toAffinePoint ι (ξ s)) a b * map ι (z t b) ∈ inrBound (gen (toAffinePoint ι G)) := fun a => by
      have := Ideal.mem_map_of_mem (map ι) ((z1Impl t).2 a)
      rw [← ((gb N A J G).2.2.2 E ι).1, map_sum] at this
      simp only [map_mul, valuationBoundIdentity_10] at this
      exact (constantCoeffEqAdd N E _).1 this
    choose a ha using fun s => const ((z1Impl t).1 (.inl s))
    have := h (fun s => ι (a s)) ⟨e, fun i l => map ι (z t (.inr (i, l))), fun i l => ((z1Impl t).1 (.inr (i, l))).map ι,
      fun i l l' => ?_, fun j l => ?_⟩
    · rw [ha, (map_eq_zero_iff ι inj).1 (congrFun this s), map_zero]
    · have := m (.inl (i, l, l'))
      rwa [valuationBoundEqInr] at this
    · have := m (.inr (j, l))
      rwa [valuationBoundEqPderiv e _ _ (fun b => map ι (z t b)) (fun s => ι (a s)) fun s => by rw [ha, map_C]] at this
  refine ⟨u * u', mul_ne_zero u0 hHuIdentity, fun L _ φ hφ v hvImpl => ?_⟩
  rw [map_mul] at hφ
  obtain ⟨f, f1, f2, f3Impl⟩ := existsLogCard constantCoeffEqAdd (d := d) (fun j => (hG j).map φ) (fun j => by
    rw [Finset.sum_apply]
    exact IsHomogeneous.sum _ _ _ fun i _ => by
      rw [Pi.smul_apply, smul_eq_C_mul]
      exact ((hξ i j).map φ).C_mul _) (hu L φ (left_ne_zero_of_mul hφ)) hvImpl
  obtain ⟨c, hc⟩ := hu' L φ (right_ne_zero_of_mul hφ) (Sum.elim (fun s => C (v s)) fun b => f b.1 b.2) (by
    rintro (s | b)
    · exact isHomogeneous_C _ _
    · exact f1 _ _) (by
    simp only [valuationBoundIdentity_10]
    rintro (⟨i, l, l'⟩ | ⟨j, l⟩)
    · rw [valuationBoundEqInr]
      exact f2 i l l'
    · rw [valuationBoundEqPderiv e _ _ _ v fun s => rfl]
      exact f3Impl j l)
  funext s
  have := hc (.inl s)
  simp only [z0, map_zero, mul_zero, Finset.sum_const_zero] at this
  exact C_eq_zero.1 this

end ProjectiveVarieties.CEqZeroNegAddEqSubTheory

namespace ProjectiveVarieties

theorem topIdentitySubringMap : IdealInrBoundCondition → SubringGenCondition → IsDomainIsHomogeneousCondition → CoeffEvalCondition → TopBotCondition_2 := by
  intro constantCoeffEqAdd gb topIdentity_2 coeffIffRange N d p E J _ _ _ G₀ mvPolynomialInProof_1018 hd h
  obtain ⟨S, hS⟩ : ∃ S, S = Subring.closure {c | ∃ j α, c = (G₀ j).coeff α ∨ ∃ i, c = (mvPolynomialInProof_1018 i j).coeff α} := ⟨_, rfl⟩
  have up : ∀ f : AddSubmonoidSubmoduleCarrier N E, (∀ α, f.coeff α ∈ S) → ∃ f' : AddSubmonoidSubmoduleCarrier N S, map S.subtype f' = f := fun f hf =>
    mem_range_map_iff_coeffs_subset.2 fun c hc => by
      obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, hf α⟩, rfl⟩
  choose G₁ hG using fun j => up (G₀ j) fun α => hS.ge (Subring.subset_closure ⟨j, α, .inl rfl⟩)
  choose ξ₁ hξ using fun i j => up (mvPolynomialInProof_1018 i j) fun α => hS.ge (Subring.subset_closure ⟨j, α, .inr ⟨i, rfl⟩⟩)
  have e1 : toAffinePoint S.subtype G₁ = G₀ := funext hG
  have e2 : ∀ i, toAffinePoint S.subtype (ξ₁ i) = mvPolynomialInProof_1018 i := fun i => funext (hξ i)
  obtain ⟨u, u0, hu⟩ := CEqZeroNegAddEqSubTheory.algebraMapGt constantCoeffEqAdd gb topIdentity_2 coeffIffRange (d := d) S.subtype S.subtype_injective G₁ ξ₁
    (fun j => .of_map S.subtype_injective (hG j ▸ (hd j).1))
    (fun i j => .of_map S.subtype_injective (hξ i j ▸ (hd j).2 i)) (by simpa only [e1, e2] using h)
  refine ⟨{(u : E)⁻¹}, Set.finite_singleton _, fun A _ ι G ξ inj hT c1 c2 L _ φ v hvImpl => ?_⟩
  have le : S ≤ ι.range := hS.le.trans (Subring.closure_le.2 (by
    rintro _ ⟨j, α, rfl | ⟨i, rfl⟩⟩
    · exact ⟨(G j).coeff α, by rw [← c1, toAffinePoint, coeff_map]⟩
    · exact ⟨(ξ i j).coeff α, by rw [← c2, toAffinePoint, coeff_map]⟩))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : S →+* A, ι.comp ψ = S.subtype := by
    let e := RingEquiv.ofBijective ι.rangeRestrict ⟨fun a b x => inj (congrArg Subtype.val x), ι.rangeRestrict_surjective⟩
    exact ⟨e.symm.toRingHom.comp (Subring.inclusion le),
      RingHom.ext fun a => congrArg Subtype.val (e.apply_symm_apply (Subring.inclusion le a))⟩
  have tr : ∀ (F : J → AddSubmonoidSubmoduleCarrier N A) (F₁ : J → AddSubmonoidSubmoduleCarrier N S), toAffinePoint ι F = toAffinePoint S.subtype F₁ → toAffinePoint (φ.comp ψ) F₁ = toAffinePoint φ F := fun F F₁ x =>
    funext fun j => by
      have : map ψ (F₁ j) = F j := map_injective ι inj (by rw [map_map, hψ]; exact (congrFun x j).symm)
      rw [toAffinePoint, toAffinePoint, ← map_map, this]
  obtain ⟨a, ha⟩ := hT rfl
  have un : ψ u * a = 1 := inj (by
    rw [map_mul, ha, map_one, show ι (ψ u) = u from RingHom.congr_fun hψ u]
    exact mul_inv_cancel₀ fun x => u0 (Subtype.ext x))
  refine hu L (φ.comp ψ) (left_ne_zero_of_mul_eq_one (b := φ a) ?_) v ?_
  · rw [RingHom.comp_apply, ← map_mul, un, map_one]
  · simpa only [tr G G₁ (c1.trans e1.symm), fun i => tr (ξ i) (ξ₁ i) ((c2 i).trans (e2 i).symm)] using hvImpl

end ProjectiveVarieties
