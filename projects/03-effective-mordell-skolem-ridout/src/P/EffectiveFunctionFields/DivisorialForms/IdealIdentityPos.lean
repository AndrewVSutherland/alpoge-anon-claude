module
public import P.EffectiveFunctionFields.DivisorialForms.Sized
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Fintype
open scoped Nat

variable {g M : ℕ}

private theorem boundedDegree_18 {σ : Type} {b b' : ℕ} (h : b ≤ b') {p : MvPolynomial σ ℤ} (hp : Bounded b p) :
    Bounded b' p :=
  (boundedDegree_2 σ σ b b' p 0).1 h hp

private theorem boundedDegreeRename {σ τ : Type} (f : σ → τ) {b : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded b p) :
    Bounded b (rename f p) :=
  (boundedDegree_2 σ τ b b p 0).2.2.2.2.2.2.2.2.2.1 hp f

private theorem boundedDegree_115 {σ : Type} (i : σ) {b : ℕ} {q : MvPolynomial σ ℤ} (hq : Bounded b q) :
    Bounded (b + 2) (1 - X i * q) := by
  have hMvPolynomialIdentity_19 : Bounded (b + 1) (X i * q) := by
    have h := (boundedDegree_2 σ σ 1 b (X i) q).2.2.2.2.2.2.1 ((boundedDegree_2 σ σ 1 b (X i) q).2.2.1 i) hq
    rwa [add_comm] at h
  have hC : Bounded (b + 1) (C 1 : MvPolynomial σ ℤ) :=
    (boundedDegree_2 σ σ (b + 1) 0 (C 1) 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hneg : Bounded (b + 1) (-(X i * q)) := (boundedDegree_2 σ σ (b + 1) 0 (X i * q) 0).2.2.2.2.1 hMvPolynomialIdentity_19
  have h := (boundedDegree_2 σ σ (b + 1) 0 (C 1) (-(X i * q))).2.2.2.2.2.1 hC hneg
  rwa [map_one, ← sub_eq_add_neg] at h

private theorem mvPolynomialIdentity_7 {σ A B F : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] [FunLike F A B]
    [RingHomClass F A B] (e : F) (v : σ → A) (P : MvPolynomial σ ℤ) :
    e (aeval v P) = aeval (fun i => e (v i)) P := by
  rw [← RingHom.coe_coe e, map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

private theorem cardCarrierEqIdealIdentity (P : GenRootAlgebraMapWeightedData g M) :
    evalEqZero_4 (fun l => fractionRingSubalgebraOpens g (P.cardCarrier l)) = P.idealIdentity_3 := by
  ext F
  change F ∈ RingHom.ker _ ↔ F ∈ RingHom.ker _
  rw [RingHom.mem_ker, RingHom.mem_ker]
  let e : FractionRingSubalgebraOpensCarrier g →+* SubalgebraOpensCarrier g := fractionRingSubalgebraOpens g
  have h : aeval (fun l => fractionRingSubalgebraOpens g (P.cardCarrier l)) F = e (aeval P.cardCarrier F) :=
    (mvPolynomialIdentity_7 e P.cardCarrier F).symm
  rw [h, map_eq_zero_iff e e.injective]

private theorem castRingHomMemIdeal {σ κ : Type} (J : Ideal (MvPolynomial σ ℤ)) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ j, f j ∈ J) (h : MvPolynomial σ ℤ) (n : ℕ)
    (hn : (n : MvPolynomial (σ ⊕ Unit) ℤ) ∈ Ideal.span (Set.range (Sum.elim (fun j => rename Sum.inl (f j))
      fun _ : Unit => 1 - X (Sum.inr ()) * rename Sum.inl h))) :
    ∃ e : ℕ, h ^ e * C (n : ℤ) ∈ J := by
  let R := MvPolynomial σ ℤ ⧸ J
  let hR : R := Ideal.Quotient.mk J h
  let L := Localization.Away hR
  let v : σ ⊕ Unit → L :=
    Sum.elim (fun i => algebraMap R L (Ideal.Quotient.mk J (X i))) fun _ => IsLocalization.Away.invSelf hR
  let ψ : MvPolynomial (σ ⊕ Unit) ℤ →+* L := eval₂Hom (Int.castRingHom L) v
  have hψ : ∀ p : MvPolynomial σ ℤ, ψ (rename Sum.inl p) = algebraMap R L (Ideal.Quotient.mk J p) := by
    intro p
    have e : eval₂Hom (Int.castRingHom L) (v ∘ Sum.inl) = (algebraMap R L).comp (Ideal.Quotient.mk J) :=
      MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [v]
    simp only [ψ, coe_eval₂Hom, eval₂_rename]
    exact DFunLike.congr_fun e p
  have hkerImpl : Ideal.span (Set.range (Sum.elim (fun j => rename Sum.inl (f j))
      fun _ : Unit => 1 - X (Sum.inr ()) * rename Sum.inl h)) ≤ RingHom.ker ψ := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases j with j | u
    · rw [Sum.elim_inl, hψ, Ideal.Quotient.eq_zero_iff_mem.mpr (hf j), map_zero]
    · rw [Sum.elim_inr, map_sub, map_one, map_mul, hψ]
      simp only [ψ, coe_eval₂Hom, eval₂_X, v, Sum.elim_inr]
      rw [mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
  have h0 : algebraMap R L (n : R) = 0 := by
    have := hkerImpl hn
    rw [RingHom.mem_ker, map_natCast] at this
    rwa [map_natCast]
  obtain ⟨⟨m, hm⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers hR) L _).mp h0
  obtain ⟨e, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hm
  refine ⟨e, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_mul, map_pow, map_natCast C, map_natCast]
  exact hm0

private theorem powMemIdealIdentity {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : ArithmeticAbelianHeightsCondition_8 G) {P : GenRootAlgebraMapWeightedData g M}
    {s B : ℕ} (hsB : s ≤ B) (hI : Fintype.card P.CardCarrier ≤ B) (f : Fin (G s) → MvPolynomial P.CardCarrier ℤ)
    (hf : ∀ j, f j ∈ P.idealIdentity_3 ∧ Bounded (G s) (f j))
    (hgen : ∀ F ∈ P.idealIdentity_3, ∃ a : ℕ, (G s)! ^ a • F ∈ Ideal.span (Set.range f))
    {α : Type} [Fintype α] (hα : Fintype.card α ≤ B) (V : α → MvPolynomial P.CardCarrier ℤ) (hVbImpl : ∀ a, Bounded B (V a))
    (q : MvPolynomial P.CardCarrier ℤ) (hqb : Bounded B q) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hq : C (N₀ : ℤ) * q ∈ (P.idealIdentity_3 ⊔ Ideal.span (Set.range V)).radical) :
    C (((G^[3] B)! : ℕ) : ℤ) * q ∈ (P.idealIdentity_3 ⊔ Ideal.span (Set.range V)).radical := by
  classical
  set J := P.idealIdentity_3 ⊔ Ideal.span (Set.range V) with hJImpl
  let F : (Fin (G s) ⊕ α) ⊕ Unit → MvPolynomial (P.CardCarrier ⊕ Unit) ℤ :=
    Sum.elim (fun j => rename Sum.inl (Sum.elim f V j)) fun _ => 1 - X (Sum.inr ()) * rename Sum.inl q
  have h2B : 2 * B + 2 ≤ G B := by
    have h1 : (B + 2) ^ 2 ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 B
    nlinarith
  have hsum : G s + (2 * B + 2) ≤ G^[2] B := hG.add_memInProof (i := 1) (hG.1 hsB) h2B
  have hB2 : B + 2 ≤ G^[2] B := hG.addLeMax 2 B
  have hMvPolynomialEqZero : G s ≤ G^[2] B := by omega
  have hcard : Fintype.card (P.CardCarrier ⊕ Unit) + Fintype.card ((Fin (G s) ⊕ α) ⊕ Unit) ≤ G^[2] B := by
    have hI' := hI
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at hI' ⊢
    omega
  have hbdImpl : ∀ j, Bounded (G^[2] B) (F j) := by
    rintro ((j | a) | u)
    · exact boundedDegreeRename _ (boundedDegree_18 hMvPolynomialEqZero (hf j).2)
    · exact boundedDegreeRename _ (boundedDegree_18 (by omega) (hVbImpl a))
    · exact boundedDegree_18 hB2 (boundedDegree_115 _ (boundedDegreeRename _ hqb))
  have hz : ∀ x : P.CardCarrier ⊕ Unit → ℂ, ∃ j, aeval x (F j) ≠ 0 := by
    intro x
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have hAevalIdentity_4 : ∀ p : MvPolynomial P.CardCarrier ℤ, aeval x (rename Sum.inl p) = aeval (x ∘ Sum.inl) p :=
      fun p => by rw [aeval_rename]
    have hfz : ∀ j, aeval (x ∘ Sum.inl) (f j) = 0 := fun j => by rw [← hAevalIdentity_4]; exact hcon (Sum.inl (Sum.inl j))
    have hAevalEqInl : ∀ a, aeval (x ∘ Sum.inl) (V a) = 0 := fun a => by rw [← hAevalIdentity_4]; exact hcon (Sum.inl (Sum.inr a))
    have hJ0Impl : J ≤ RingHom.ker (aeval (x ∘ Sum.inl) : MvPolynomial P.CardCarrier ℤ →ₐ[ℤ] ℂ) := by
      refine sup_le (fun E hE => ?_) (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun a => RingHom.mem_ker.mpr (hAevalEqInl a)))
      obtain ⟨a, ha⟩ := hgen E hE
      have hs : Ideal.span (Set.range f) ≤ RingHom.ker (aeval (x ∘ Sum.inl) : MvPolynomial P.CardCarrier ℤ →ₐ[ℤ] ℂ) :=
        Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j => RingHom.mem_ker.mpr (hfz j))
      have h0 := hs ha
      rw [RingHom.mem_ker, map_nsmul, nsmul_eq_mul] at h0
      rw [RingHom.mem_ker]
      refine (mul_eq_zero.mp h0).resolve_left ?_
      exact_mod_cast pow_ne_zero _ (Nat.factorial_ne_zero _)
    obtain ⟨m, hm⟩ := hq
    have h1 := hJ0Impl hm
    rw [RingHom.mem_ker, map_pow, map_mul, aeval_C] at h1
    have hqz : aeval (x ∘ Sum.inl) q = 0 := by
      refine (mul_eq_zero.mp (eq_zero_of_pow_eq_zero h1)).resolve_left ?_
      simpa using hN₀.ne'
    have h3 := hcon (Sum.inr ())
    simp only [F, Sum.elim_inr, map_sub, map_one, map_mul, aeval_X, hAevalIdentity_4, hqz, mul_zero, sub_zero] at h3
    exact one_ne_zero h3
  have hmem := (hT.2.1.2.2.2.1 (G^[2] B) (P.CardCarrier ⊕ Unit) ((Fin (G s) ⊕ α) ⊕ Unit) F hcard hbdImpl hz)
  have hN : G (G^[2] B) = G^[3] B := (Function.iterate_succ_apply' G 2 B).symm
  rw [hN] at hmem
  have hF : F = Sum.elim (fun j => rename Sum.inl (Sum.elim f V j))
      fun _ : Unit => 1 - X (Sum.inr ()) * rename Sum.inl q := rfl
  rw [hF] at hmem
  obtain ⟨e, he⟩ := castRingHomMemIdeal J (Sum.elim f V)
    (fun j => by
      rcases j with j | a
      · exact Ideal.mem_sup_left (hf j).1
      · exact Ideal.mem_sup_right (Ideal.subset_span ⟨a, rfl⟩)) q _ hmem
  refine ⟨e + 1, ?_⟩
  have h : (C (((G^[3] B)! : ℕ) : ℤ) * q) ^ (e + 1) =
      (C (((G^[3] B)! : ℕ) : ℤ) ^ e * q) * (q ^ e * C (((G^[3] B)! : ℕ) : ℤ)) := by ring
  rw [h]
  exact J.mul_mem_left _ he

theorem idealIdentityPos_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : ArithmeticAbelianHeightsCondition_8 G) {P : GenRootAlgebraMapWeightedData g M}
    {s B : ℕ} (hP : LevelSizedElimConeData P s) (hsB : s ≤ B) (hgood : ArithmeticAbelianHeightsCondition_13 g M)
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.CardCarrier ℤ)
    (hW : ∀ f, aeval P.cardCarrier (W f) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_3 M f))
    (hsizeInProof_2 : ∀ f, Bounded B (W f)) (D : (Fin g → CharZeroDerivationRankGermData g M) → MvPolynomial P.CardCarrier ℤ)
    (hD : ∀ E, aeval P.cardCarrier (D E) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_4 M E))
    (hDb : ∀ E, Bounded B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.CardCarrier ℤ)
    (hch : ∀ k, ∃ n : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ, (∀ σ, n σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ) ∧
      aeval P.cardCarrier (ch k) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n))
    (boundedDegree_144 : ∀ k, Bounded B (ch k))
:
    ∃ N : ℕ, 0 < N ∧ N ∣ (G^[3] B)! ∧ ∀ k,
      C (N : ℤ) * ch k ∈ (P.idealIdentity_3 ⊔ Ideal.span (Set.range W)).radical ∧
        C (N : ℤ) * ch k ∈ (P.idealIdentity_3 ⊔ Ideal.span (Set.range D)).radical := by
  classical
  obtain ⟨N₀, hN₀, hHgood_7⟩ := P.idealIdentityPos hgood.2.2.2.2.2.2.2.1 hc W hW D hD ch hch
  obtain ⟨τ, _, y, hy, hfam⟩ := hP.sized
  have hc := hfam.2.1
  simp only [Fintype.card_sum, Fintype.card_option] at hc
  have hI : Fintype.card P.CardCarrier ≤ B := by simp only [Fintype.card_sum]; omega
  have hframe : Fintype.card (Frame g M) ≤ B := by omega
  have evalPderiv_4 : Fintype.card (Fin g → CharZeroDerivationRankGermData g M) ≤ B := by omega
  obtain ⟨f, hf, hgen⟩ := hT.2.2.1 (FieldCharZeroCharZeroQuotData.mk (SubalgebraOpensCarrier g) τ y hy) s P.CardCarrier
    (fun l => fractionRingSubalgebraOpens g (P.cardCarrier l)) ⟨hfam.1, by simp only [Fintype.card_sum]; omega,
      fun l => hfam.2.2 (Sum.inl l)⟩
  rw [cardCarrierEqIdealIdentity] at hf hgen
  refine ⟨(G^[3] B)!, Nat.factorial_pos _, dvd_rfl, fun k => ⟨?_, ?_⟩⟩
  · exact powMemIdealIdentity hG hT hsB hI f hf hgen hframe W hsizeInProof_2 (ch k) (boundedDegree_144 k) hN₀ (hHgood_7 k).1
  · exact powMemIdealIdentity hG hT hsB hI f hf hgen evalPderiv_4 D hDb (ch k) (boundedDegree_144 k) hN₀ (hHgood_7 k).2

end Arithmetic.AbelianHeights.SizedThetaPresentations
