import P.MilnorWoodMethod.GoodReductionHeights.Target
import P.MilnorWoodMethod.GoodReductionHeights.SystemValuation

noncomputable section

open MvPolynomial

namespace Arithmetic.MilnorWood.Cone

private def arithmeticCone_4 {R : Type} [Zero R] {n : ℕ} (f : Fin n → R) (len : ℕ) (l : Fin len) : R :=
  if h : (l : ℕ) < n then f ⟨l, h⟩ else 0

private def System.lenInProof_11 (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (S : ι → Fin Q.r)
    (z : ι → Fin Q.N → R) (n₁ n₂ len : ℕ) : Fin 4 → Fin len → R :=
  ![arithmeticCone_4 (symm (Q.ackBound z) n₁) len, arithmeticCone_4 (symm (Q.den z) n₁) len,
    arithmeticCone_4 (symm (Q.supportLeLog S z) n₂) len, arithmeticCone_4 (symm (Q.algebIdentity S z) n₂) len]

private lemma comapEqW_2 {L M : Type} [Field L] [Field M] (f : L →+* M)
    (O : ValuationSubring L) : ∃ O' : ValuationSubring M, O'.comap f = O := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (f.comp O.subtype)
  refine ⟨A, ValuationSubring.ext _ _ fun x => ⟨fun hfx => ?_, fun hx => hA ⟨x, hx⟩⟩⟩
  rw [ValuationSubring.mem_comap] at hfx
  by_contra hx
  have hx0 : x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
  have hunit : IsUnit ((f.comp O.subtype).codRestrict A.toSubring hA ⟨x⁻¹, hinv⟩) :=
    isUnit_iff_exists_inv.mpr ⟨⟨f x, hfx⟩, Subtype.ext (by
      simp [inv_mul_cancel₀ ((map_ne_zero f).mpr hx0)])⟩
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (IsUnit.of_map _ _ hunit)
  have : (u : L) = x := by
    have h := congrArg Subtype.val hu
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h
    field_simp at h
    exact h
  exact hx (this ▸ u.2)

private lemma comapIffValuation_32 {L M : Type} [Field L] [Field M] (f : L →+* M) (O : ValuationSubring M)
    (a b : L) : (O.comap f).valuation a ≤ (O.comap f).valuation b ↔ O.valuation (f a) ≤ O.valuation (f b) := by
  have key : ∀ {F : Type} [Field F] (A : ValuationSubring F) (a b : F), b ≠ 0 →
      (A.valuation a ≤ A.valuation b ↔ a / b ∈ A) := by
    intro F _ A a b hb
    rw [← A.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hb))]
  by_cases hb : b = 0
  · subst hb
    simp
  · rw [key _ _ _ hb, key _ _ _ ((map_ne_zero f).mpr hb), ValuationSubring.mem_comap, map_div₀]

private lemma iffExistsMaxElim {ι κ Γ : Type} [Finite κ] [Nonempty κ] [LinearOrder Γ] (f : ι → Γ) (g : κ → Γ) :
    (∃ j, ∀ i, f i ≤ g j) ↔ ∀ i, ∃ j, f i ≤ g j := by
  refine ⟨fun ⟨j, hj⟩ i => ⟨j, hj i⟩, fun h => ?_⟩
  obtain ⟨j, hj⟩ := Finite.exists_max g
  exact ⟨j, fun i => (h i).elim fun j' h' => h'.trans (hj j')⟩

private lemma valuationIff_65 (hS : CardValuationSubringCondition) {M ι κ : Type} [Field M] [Fintype ι] [Fintype κ] [Nonempty ι]
    [Nonempty κ] (O : ValuationSubring M) (a : ι → M) (b : κ → M) (c : M) {n len : ℕ}
    (hι : Fintype.card ι ≤ n) (hκ : Fintype.card κ ≤ n) (hn : n ≤ len) :
    (∀ l, ∃ l', O.valuation (c ^ n.factorial * arithmeticCone_4 (symm a n) len l) ≤
      O.valuation (arithmeticCone_4 (symm b n) len l')) ↔ ∀ i, ∃ j, O.valuation (c * a i) ≤ O.valuation (b j) := by
  set v := O.valuation
  have hn₀ : 0 < n := Fintype.card_pos.trans_le hι
  have hfac : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  obtain ⟨hA₁, hA₂⟩ := (hS M ι a n hι).1 O
  obtain ⟨hB₁, hB₂⟩ := (hS M κ b n hκ).1 O
  have hpad : ∀ {e : Fin n → M} {k : Fin n}, arithmeticCone_4 e len ⟨k, k.2.trans_le hn⟩ = e k := by
    intro e k
    simp [arithmeticCone_4]
  have hpowImpl : ∀ s t : ValuationSubring.ValueGroup O, s ^ n.factorial ≤ t ^ n.factorial ↔ s ≤ t :=
    fun s t => pow_le_pow_iff_left₀ zero_le zero_le hfac
  calc (∀ l, ∃ l', v (c ^ n.factorial * arithmeticCone_4 (symm a n) len l) ≤ v (arithmeticCone_4 (symm b n) len l'))
      ↔ ∀ k, ∃ k', v (c ^ n.factorial * symm a n k) ≤ v (symm b n k') := by
        constructor
        · intro H k
          obtain ⟨l', hl'⟩ := H ⟨k, k.2.trans_le hn⟩
          rw [hpad] at hl'
          by_cases hl : (l' : ℕ) < n
          · exact ⟨⟨l', hl⟩, by simpa [arithmeticCone_4, hl] using hl'⟩
          · refine ⟨⟨0, hn₀⟩, hl'.trans ?_⟩
            simp [arithmeticCone_4, hl]
        · intro H l
          by_cases hl : (l : ℕ) < n
          · obtain ⟨k', hk'⟩ := H ⟨l, hl⟩
            exact ⟨⟨k', k'.2.trans_le hn⟩, by simpa [arithmeticCone_4, hl] using hk'⟩
          · exact ⟨⟨0, hn₀.trans_le hn⟩, by simp [arithmeticCone_4, hl]⟩
    _ ↔ ∀ i, ∃ j, v (c * a i) ≤ v (b j) := by
        constructor
        · intro H i
          obtain ⟨k, hk⟩ := hA₁ i
          obtain ⟨k', hk'⟩ := H k
          obtain ⟨j, hj⟩ := hB₂ k'
          refine ⟨j, (hpowImpl _ _).mp ?_⟩
          calc v (c * a i) ^ n.factorial = v c ^ n.factorial * v (a i) ^ n.factorial := by rw [map_mul, mul_pow]
            _ ≤ v c ^ n.factorial * v (symm a n k) := by gcongr
            _ = v (c ^ n.factorial * symm a n k) := by rw [map_mul, map_pow]
            _ ≤ v (symm b n k') := hk'
            _ ≤ v (b j) ^ n.factorial := hj
        · intro H k
          obtain ⟨i, hi⟩ := hA₂ k
          obtain ⟨j, hj⟩ := H i
          obtain ⟨k', hk'⟩ := hB₁ j
          refine ⟨k', ?_⟩
          calc v (c ^ n.factorial * symm a n k) = v c ^ n.factorial * v (symm a n k) := by rw [map_mul, map_pow]
            _ ≤ v c ^ n.factorial * v (a i) ^ n.factorial := by gcongr
            _ = v (c * a i) ^ n.factorial := by rw [map_mul, mul_pow]
            _ ≤ v (b j) ^ n.factorial := (hpowImpl _ _).mpr hj
            _ ≤ v (symm b n k') := hk'

private lemma lenNeZero_2 (hS : CardValuationSubringCondition) {M ι : Type} [Field M] [Fintype ι] [Nonempty ι]
    (a : ι → M) {n len : ℕ} (hι : Fintype.card ι ≤ n) (hn : n ≤ len) (ha : ∃ i, a i ≠ 0) :
    ∃ l, arithmeticCone_4 (symm a n) len l ≠ 0 := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨k, hk⟩ := ((hS M ι a n hι).1 ⊤).1 i
  refine ⟨⟨k, k.2.trans_le hn⟩, fun h0 => hi ?_⟩
  simp only [arithmeticCone_4, k.2, dite_true, Fin.eta] at h0
  rw [h0, map_zero, le_zero_iff, pow_eq_zero_iff (Nat.factorial_ne_zero n)] at hk
  exact (Valuation.zero_iff _).mp hk

private lemma mapPowEsymmMapValEq {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (f : R →+* R') (a : ι → R) (n : ℕ)
    (k : Fin n) : f (symm a n k) = symm (f ∘ a) n k := by
  simp only [symm, map_pow, Finset.esymm_map_val, map_sum, map_prod, Function.comp_apply]

private lemma mvPolynomialIdentity_7 {R R' σ : Type} [CommRing R] [CommRing R'] (f : R →+* R') (z : σ → R)
    (P : MvPolynomial σ ℤ) : f (aeval z P) = aeval (f ∘ z) P :=
  comp_aeval_apply (f := z) f.toIntAlgHom P

private lemma System.ackBoundIdentity (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (f : R →+* R')
    (z : ι → Fin Q.N → R) (t : ι → Fin Q.N) : f (Q.ackBound z t) = Q.ackBound (fun i => f ∘ z i) t := by
  simp only [System.ackBound, System.toNatElim, map_prod, apply_ite f, map_pow, map_zero, Function.comp_apply]

private lemma System.denIdentity_5 (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι]
    (f : R →+* R') (z : ι → Fin Q.N → R) (t : ι × (ι → Fin Q.N)) :
    f (Q.den z t) = Q.den (fun i => f ∘ z i) t := by
  simp only [System.den, System.toNatElim, map_prod, apply_ite f, map_pow, map_zero, Function.comp_apply]

private lemma System.systemElimGt (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (i : ι) (p : Option (Fin Q.N) × Option (Fin Q.q)) :
    f (Q.valuationEqOne_2 S z i p) = Q.valuationEqOne_2 S (fun i => f ∘ z i) i p := by
  obtain ⟨p₁, p₂⟩ := p
  cases p₁ <;> cases p₂ <;> simp only [System.valuationEqOne_2, Option.elim, map_mul, map_one, mvPolynomialIdentity_7] <;> rfl

private lemma System.systemMapProdGt (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (f : R →+* R')
    (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (t : ι → Option (Fin Q.N) × Option (Fin Q.q)) :
    f (Q.supportLeLog S z t) = Q.supportLeLog S (fun i => f ∘ z i) t := by
  simp only [System.supportLeLog, map_prod, Q.systemElimGt]

private lemma System.algebIdentityIdentity (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι]
    (f : R →+* R') (S : ι → Fin Q.r) (z : ι → Fin Q.N → R)
    (t : (ι × Fin Q.q) × (ι → Option (Fin Q.N) × Option (Fin Q.q))) :
    f (Q.algebIdentity S z t) = Q.algebIdentity S (fun i => f ∘ z i) t := by
  simp only [System.algebIdentity, map_mul, map_prod, Q.systemElimGt, mvPolynomialIdentity_7]

private lemma lenIdentity_2 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {n : ℕ} (g : Fin n → R)
    (len : ℕ) (l : Fin len) : f (arithmeticCone_4 g len l) = arithmeticCone_4 (f ∘ g) len l := by
  unfold arithmeticCone_4
  split_ifs <;> simp

private lemma System.lenIdentity_4 (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι]
    [DecidableEq ι] (f : R →+* R') (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (n₁ n₂ len : ℕ) (k : Fin 4) (l : Fin len) :
    f (Q.lenInProof_11 S z n₁ n₂ len k l) = Q.lenInProof_11 S (fun i => f ∘ z i) n₁ n₂ len k l := by
  have hnum : f ∘ Q.ackBound z = Q.ackBound (fun i => f ∘ z i) := funext (Q.ackBoundIdentity f z)
  have hden : f ∘ Q.den z = Q.den (fun i => f ∘ z i) := funext (Q.denIdentity_5 f z)
  have hUnivGtGood : f ∘ Q.supportLeLog S z = Q.supportLeLog S (fun i => f ∘ z i) := funext (Q.systemMapProdGt f S z)
  have hgood : f ∘ Q.algebIdentity S z = Q.algebIdentity S (fun i => f ∘ z i) := funext (Q.algebIdentityIdentity f S z)
  fin_cases k <;>
    simp only [System.lenInProof_11, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, lenIdentity_2] <;>
    congr 1 <;> funext m <;> simp only [Function.comp_apply, mapPowEsymmMapValEq, hnum, hden, hUnivGtGood, hgood]

private lemma System.existsFormsAlgebraMap (hL : SystemIsPointCondition) (Q : System) {K L : Type} [Field K] [Field L]
    [Algebra K L] (x : Fin Q.N → K) (σ : L ≃ₐ[K] L) :
    ∃ e : Q.formsImpl (algebraMap K L ∘ x) ≃ Q.formsImpl (algebraMap K L ∘ x), ∀ i, (e i).1 = (i.1.1, σ ∘ i.1.2) := by
  have hmem : ∀ τ : L ≃ₐ[K] L, ∀ i : Q.formsImpl (algebraMap K L ∘ x),
      (i.1.1, τ ∘ i.1.2) ∈ Q.formsImpl (algebraMap K L ∘ x) := by
    intro τ i
    have h := (hL Q L L (τ : L →+* L) (algebraMap K L ∘ x)).2.1 i.1 i.2
    have hx : (τ : L →+* L) ∘ (algebraMap K L ∘ x) = algebraMap K L ∘ x := funext fun p => τ.commutes (x p)
    rw [hx] at h
    exact h
  refine ⟨⟨fun i => ⟨_, hmem σ i⟩, fun i => ⟨_, hmem σ.symm i⟩, fun i => ?_, fun i => ?_⟩, fun i => rfl⟩ <;>
    exact Subtype.ext (Prod.ext rfl (funext fun p => by simp))

private lemma System.ackBoundIdentity_4 (Q : System) {R ι : Type} [CommRing R] [Fintype ι] (z : ι → Fin Q.N → R)
    (e : ι ≃ ι) (t : ι → Fin Q.N) : Q.ackBound (z ∘ e) t = Q.ackBound z (t ∘ e.symm) :=
  Fintype.prod_equiv e _ _ fun i => by simp [System.toNatElim]

private lemma System.denIdentity_19 (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (z : ι → Fin Q.N → R) (e : ι ≃ ι) (t : ι × (ι → Fin Q.N)) :
    Q.den (z ∘ e) t = Q.den z (e t.1, t.2 ∘ e.symm) :=
  Finset.prod_equiv e (fun i => by simp [e.injective.ne_iff]) fun i _ => by simp [System.toNatElim]

private lemma System.systemEq (Q : System) {R ι : Type} [CommRing R] (S : ι → Fin Q.r)
    (z : ι → Fin Q.N → R) (e : ι ≃ ι) (hS : ∀ i, S (e i) = S i) (i : ι)
    (p : Option (Fin Q.N) × Option (Fin Q.q)) : Q.valuationEqOne_2 S (z ∘ e) i p = Q.valuationEqOne_2 S z (e i) p := by
  simp [System.valuationEqOne_2, hS]

private lemma System.prodEquivSystemEqEq (Q : System) {R ι : Type} [CommRing R] [Fintype ι] (S : ι → Fin Q.r)
    (z : ι → Fin Q.N → R) (e : ι ≃ ι) (hS : ∀ i, S (e i) = S i) (t : ι → Option (Fin Q.N) × Option (Fin Q.q)) :
    Q.supportLeLog S (z ∘ e) t = Q.supportLeLog S z (t ∘ e.symm) :=
  Fintype.prod_equiv e _ _ fun i => by simp [Q.systemEq S z e hS]

private lemma System.algebIdentityIdentity_2 (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (e : ι ≃ ι) (hS : ∀ i, S (e i) = S i)
    (t : (ι × Fin Q.q) × (ι → Option (Fin Q.N) × Option (Fin Q.q))) :
    Q.algebIdentity S (z ∘ e) t = Q.algebIdentity S z ((e t.1.1, t.1.2), t.2 ∘ e.symm) := by
  unfold System.algebIdentity
  congr 1
  · simp [hS]
  · exact Finset.prod_equiv e (fun i => by simp [e.injective.ne_iff]) fun i _ => by
      simp [Q.systemEq S z e hS]

private lemma System.lenMemAlgebraMap (hS : CardValuationSubringCondition) (hL : SystemIsPointCondition) (Q : System) {K L : Type} [Field K]
    [Field L] [Algebra K L] [IsGalois K L] (x : Fin Q.N → K) [Fintype (Q.formsImpl (algebraMap K L ∘ x))]
    [DecidableEq (Q.formsImpl (algebraMap K L ∘ x))] [Nonempty (Q.formsImpl (algebraMap K L ∘ x))] [Nonempty (Fin Q.N)]
    [Nonempty (Fin Q.q)] {n₁ n₂ len : ℕ}
    (h₁ : Fintype.card (Q.formsImpl (algebraMap K L ∘ x) × (Q.formsImpl (algebraMap K L ∘ x) → Fin Q.N)) ≤ n₁)
    (h₁' : Fintype.card (Q.formsImpl (algebraMap K L ∘ x) → Fin Q.N) ≤ n₁)
    (h₂ : Fintype.card ((Q.formsImpl (algebraMap K L ∘ x) × Fin Q.q) ×
      (Q.formsImpl (algebraMap K L ∘ x) → Option (Fin Q.N) × Option (Fin Q.q))) ≤ n₂)
    (h₂' : Fintype.card (Q.formsImpl (algebraMap K L ∘ x) → Option (Fin Q.N) × Option (Fin Q.q)) ≤ n₂)
    (k : Fin 4) (l : Fin len) :
    Q.lenInProof_11 (fun i : Q.formsImpl (algebraMap K L ∘ x) => i.1.1) (fun i => i.1.2) n₁ n₂ len k l ∈
      (algebraMap K L).range := by
  set S : Q.formsImpl (algebraMap K L ∘ x) → Fin Q.r := fun i => i.1.1
  set z : Q.formsImpl (algebraMap K L ∘ x) → Fin Q.N → L := fun i => i.1.2
  have key : ∀ σ : L ≃ₐ[K] L, ∃ e : Q.formsImpl (algebraMap K L ∘ x) ≃ Q.formsImpl (algebraMap K L ∘ x),
      (∀ i, S (e i) = S i) ∧ (fun i => (σ : L →+* L) ∘ z i) = z ∘ e := by
    intro σ
    obtain ⟨e, he⟩ := Q.existsFormsAlgebraMap hL x σ
    exact ⟨e, fun i => by simp [S, he], funext fun i => by simp [z, he]⟩
  have fIdentity : ∀ {n : ℕ} (a : Fin n → L), (∀ m, a m ∈ (algebraMap K L).range) →
      arithmeticCone_4 a len l ∈ (algebraMap K L).range := by
    intro n a ha
    unfold arithmeticCone_4
    split_ifs
    · exact ha _
    · exact zero_mem _
  fin_cases k <;> simp only [System.lenInProof_11, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    refine fIdentity _ fun m => ?_
  · refine (hS L _ (Q.ackBound z) n₁ h₁').2 K (fun σ => ?_) m
    obtain ⟨e, -, he⟩ := key σ
    refine ⟨e.arrowCongr (Equiv.refl _), funext fun t => ?_⟩
    have h := Q.ackBoundIdentity (σ : L →+* L) z t
    rw [he, Q.ackBoundIdentity_4] at h
    exact h
  · refine (hS L _ (Q.den z) n₁ h₁).2 K (fun σ => ?_) m
    obtain ⟨e, -, he⟩ := key σ
    refine ⟨e.prodCongr (e.arrowCongr (Equiv.refl _)), funext fun t => ?_⟩
    have h := Q.denIdentity_5 (σ : L →+* L) z t
    rw [he, Q.denIdentity_19] at h
    exact h
  · refine (hS L _ (Q.supportLeLog S z) n₂ h₂').2 K (fun σ => ?_) m
    obtain ⟨e, hSe, he⟩ := key σ
    refine ⟨e.arrowCongr (Equiv.refl _), funext fun t => ?_⟩
    have h := Q.systemMapProdGt (σ : L →+* L) S z t
    rw [he, Q.prodEquivSystemEqEq S z e hSe] at h
    exact h
  · refine (hS L _ (Q.algebIdentity S z) n₂ h₂).2 K (fun σ => ?_) m
    obtain ⟨e, hSe, he⟩ := key σ
    refine ⟨(e.prodCongr (Equiv.refl _)).prodCongr (e.arrowCongr (Equiv.refl _)), funext fun t => ?_⟩
    have h := Q.algebIdentityIdentity (σ : L →+* L) S z t
    rw [he, Q.algebIdentityIdentity_2 S z e hSe] at h
    exact h

private lemma System.formsBound (hL : SystemIsPointCondition) (Q : System) {K L : Type} [Field K] [Field L] [Algebra K L]
    (x : Fin Q.N → K) (hx : Q.LowOrbitRangeActionData (algebraMap K L ∘ x)) :
    (Q.formsImpl (algebraMap K (AlgebraicClosure K) ∘ x)).encard ≤ (Q.formsImpl (algebraMap K L ∘ x)).encard := by
  let φ : AlgebraicClosure K →+* AlgebraicClosure L :=
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  have hφ : φ ∘ (algebraMap K (AlgebraicClosure K) ∘ x) = algebraMap L (AlgebraicClosure L) ∘ (algebraMap K L ∘ x) :=
    funext fun p => by
      change (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (algebraMap K _ (x p)) = _
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]
      rfl
  calc _ ≤ (Q.formsImpl (algebraMap L (AlgebraicClosure L) ∘ (algebraMap K L ∘ x))).encard := by
        refine Set.encard_le_encard_of_injOn (f := fun z => (z.1, φ ∘ z.2)) (fun z hz => ?_) ?_
        · have h := (hL Q _ _ φ (algebraMap K (AlgebraicClosure K) ∘ x)).2.1 z hz
          rw [hφ] at h
          exact h
        · intro z _ z' _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (funext fun p => φ.injective (congrFun h.2 p))
    _ = _ := ((hL Q L (AlgebraicClosure L) (algebraMap L _) _).2.2 hx).2.1

theorem genusCondition_5 : GenusCondition_10 := by
  intro withTopInProof_4 clsInProof_10 skelInProof_5 sumElimInProof_5 hRootInProof_3 Q K L _ _ _ _ c x hQ hx hxL hc
  classical
  let submoduleInProof_41 : Fin Q.N → AlgebraicClosure K := algebraMap K (AlgebraicClosure K) ∘ x
  have hxb : Q.IsPointInProof submoduleInProof_41 := (hRootInProof_3 Q K (AlgebraicClosure K) (algebraMap K _) x).1.2 hx
  obtain ⟨hfin, T, hT⟩ := skelInProof_5 Q (AlgebraicClosure K) submoduleInProof_41 hQ hxb
  have : Fintype (Q.formsImpl submoduleInProof_41) := hfin.fintype
  have hcard : Fintype.card (Q.formsImpl submoduleInProof_41) ≤ c := by
    have h := (Q.formsBound hRootInProof_3 x hxL).trans hc
    rwa [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, Nat.cast_le] at h
  have hbase := (hQ.point _ submoduleInProof_41 hxb).1
  have : Nonempty (Q.formsImpl submoduleInProof_41) := ⟨⟨_, hbase⟩⟩
  have : Nonempty (Fin Q.N) := ⟨((hQ.point _ submoduleInProof_41 hxb).2.2.1 _ hbase).choose⟩
  have : Nonempty (Fin Q.q) := ⟨hx.2.choose⟩
  let S : Q.formsImpl submoduleInProof_41 → Fin Q.r := fun i => i.1.1
  let n₁ := (Q.N + 1) ^ (c + 1) * (c + 1)
  let n₂ := Fintype.card (Q.formsImpl submoduleInProof_41 → Option (Fin Q.N) × Option (Fin Q.q)) +
    Fintype.card ((Q.formsImpl submoduleInProof_41 × Fin Q.q) × (Q.formsImpl submoduleInProof_41 → Option (Fin Q.N) × Option (Fin Q.q)))
  let len := n₁ + n₂ + Q.N
  have hpowImpl : Q.N ^ Fintype.card (Q.formsImpl submoduleInProof_41) ≤ (Q.N + 1) ^ (c + 1) :=
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have h₁' : Fintype.card (Q.formsImpl submoduleInProof_41 → Fin Q.N) ≤ n₁ := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hpowImpl.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have h₁ : Fintype.card (Q.formsImpl submoduleInProof_41 × (Q.formsImpl submoduleInProof_41 → Fin Q.N)) ≤ n₁ := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul hpowImpl (by omega)
  have h₂' : Fintype.card (Q.formsImpl submoduleInProof_41 → Option (Fin Q.N) × Option (Fin Q.q)) ≤ n₂ := Nat.le_add_right _ _
  have h₂ : Fintype.card ((Q.formsImpl submoduleInProof_41 × Fin Q.q) × (Q.formsImpl submoduleInProof_41 → Option (Fin Q.N) × Option (Fin Q.q))) ≤ n₂ :=
    Nat.le_add_left _ _
  have hn₁ : n₁ ≤ len := by omega
  have hn₂ : n₂ ≤ len := by omega
  have hlen : 0 < len := lt_of_lt_of_le (by positivity) hn₁
  have : Nonempty (Fin len) := ⟨⟨0, hlen⟩⟩
  let A : Fin 4 → Fin len → AlgebraicClosure K := Q.lenInProof_11 S (fun i => i.1.2) n₁ n₂ len
  have hA : ∀ k l, A k l ∈ (algebraMap K (AlgebraicClosure K)).range :=
    Q.lenMemAlgebraMap withTopInProof_4 hRootInProof_3 x h₁ h₁' h₂ h₂'
  let y : AlgebraicClosure K → K := Function.invFun (algebraMap K (AlgebraicClosure K))
  have hy : ∀ k l, algebraMap K _ (y (A k l)) = A k l := fun k l => Function.invFun_eq (hA k l)
  obtain ⟨R₀, R, j, hR₀, hT₀, hTR, hj, hρ⟩ := sumElimInProof_5 K (AlgebraicClosure K)
    (Finset.univ.image x ∪ Finset.univ.image fun kl : Fin 4 × Fin len => y (A kl.1 kl.2)) T
  obtain ⟨xR, matrixInProof_65, hxR, hLogLeR_2, hspec⟩ := hT R hTR
  have hx₀ : ∀ p, x p ∈ R₀ := fun p => hT₀ (by simp)
  have hw₀ : ∀ k l, y (A k l) ∈ R₀ := fun k l =>
    hT₀ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (k, l))))
  let x' : Fin Q.N → R₀ := fun p => ⟨x p, hx₀ p⟩
  let u : Fin Q.N → R₀ := fun p => if 0 < Q.wt p then x' p ^ (Q.W / (Q.wt p).toNat) else 0
  have hu : ∀ p, (u p : K) = Q.pow x p := fun p => by
    simp only [u, System.pow]; split_ifs <;> simp [x']
  have hLen_6 : ∀ {F : Type} [Field F] (f : R₀ →+* F) p, f (u p) = Q.pow (f ∘ x') p := fun f p => by
    simp only [u, System.pow]; split_ifs <;> simp
  let hToOverEqSpecIdentity : Fin 4 → Fin len → R₀ := fun k l => ⟨y (A k l), hw₀ k l⟩
  let w : Fin 5 → Fin len → R₀ := ![hToOverEqSpecIdentity 0, hToOverEqSpecIdentity 1, hToOverEqSpecIdentity 2, hToOverEqSpecIdentity 3, arithmeticCone_4 u len]
  have hw0 : w 0 = hToOverEqSpecIdentity 0 := rfl
  have hw1 : w 1 = hToOverEqSpecIdentity 1 := rfl
  have hw2Impl : w 2 = hToOverEqSpecIdentity 2 := rfl
  have hPowIdentity_11 : w 3 = hToOverEqSpecIdentity 3 := rfl
  have fIdentity : ∀ {R' : Type} [Zero R'] {n : ℕ} (g : Fin n → R') (h : n ≤ len) (p : Fin n),
      arithmeticCone_4 g len ⟨p, lt_of_lt_of_le p.2 h⟩ = g p := fun g h p => by simp [arithmeticCone_4]
  refine ⟨R₀, x', len, w, hR₀, fun p => rfl, ?_, ?_⟩
  swap
  · ext a
    simp only [Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro (rfl | ⟨l, rfl⟩)
      · exact Or.inl rfl
      · show ((arithmeticCone_4 u len l : R₀) : K) = 0 ∨ ∃ p, Q.pow x p = ((arithmeticCone_4 u len l : R₀) : K)
        unfold arithmeticCone_4
        split_ifs with h
        · exact Or.inr ⟨_, (hu _).symm⟩
        · exact Or.inl rfl
    · rintro (rfl | ⟨p, rfl⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨⟨p, by omega⟩, ?_⟩
        show ((arithmeticCone_4 u len ⟨p, _⟩ : R₀) : K) = _
        rw [fIdentity u (by omega) p, hu]
  intro L' _ _ ρ₀
  obtain ⟨ρ, hMinLeLeftIdentity⟩ := hρ (AlgebraicClosure L') ((algebraMap L' (AlgebraicClosure L')).comp ρ₀)
  have key : ∀ (r : R₀) (a : R), algebraMap K (AlgebraicClosure K) r = (a : AlgebraicClosure K) →
      algebraMap L' (AlgebraicClosure L') (ρ₀ r) = ρ a := by
    intro r a h
    have : j r = a := Subtype.ext ((hj r).trans h)
    rw [← this, ← RingHom.comp_apply ρ, hMinLeLeftIdentity]
    rfl
  let wittVectorLow : Q.formsImpl submoduleInProof_41 → Fin Q.N → AlgebraicClosure L' := fun i => ρ ∘ matrixInProof_65 i
  obtain ⟨hHspecAlgebraicClosure_2, hHspecAlgebraicClosure⟩ := hspec (AlgebraicClosure L') ρ
  have hAevalEqRange : ⇑(algebraMap L' (AlgebraicClosure L')) ∘ (⇑ρ₀ ∘ x') = ⇑ρ ∘ xR :=
    funext fun p => key _ _ (hxR p).symm
  have hzb : (fun i : Q.formsImpl submoduleInProof_41 => i.1.2) = fun i => R.val ∘ matrixInProof_65 i :=
    funext fun i => funext fun p => (hLogLeR_2 i p).symm
  have hWMemM : ∀ k l, algebraMap L' (AlgebraicClosure L') (ρ₀ (hToOverEqSpecIdentity k l)) = Q.lenInProof_11 S wittVectorLow n₁ n₂ len k l := by
    intro k l
    have h : algebraMap K _ ((hToOverEqSpecIdentity k l : R₀) : K) = ((Q.lenInProof_11 S matrixInProof_65 n₁ n₂ len k l : R) : AlgebraicClosure K) := by
      show algebraMap K _ (y (A k l)) = _
      rw [hy]
      exact (congrArg (fun z => Q.lenInProof_11 S z n₁ n₂ len k l) hzb).trans
        (Q.lenIdentity_4 R.val.toRingHom S matrixInProof_65 n₁ n₂ len k l).symm
    exact (key _ _ h).trans (Q.lenIdentity_4 _ _ _ _ _ _ _ _)
  have hptImpl : Q.IsPointInProof (ρ₀ ∘ x') := (hRootInProof_3 Q L' _ (algebraMap L' (AlgebraicClosure L')) (ρ₀ ∘ x')).1.1 (hAevalEqRange ▸ hHspecAlgebraicClosure_2)
  obtain ⟨hnum, hden, hgood, hvalImpl⟩ := clsInProof_10 Q (AlgebraicClosure L') (Q.formsImpl submoduleInProof_41) S wittVectorLow (ρ ∘ xR) hQ hHspecAlgebraicClosure_2 hHspecAlgebraicClosure
  have hNeInProof : ∀ k, (∃ l, Q.lenInProof_11 S wittVectorLow n₁ n₂ len k l ≠ 0) → ∃ l, ρ₀ (hToOverEqSpecIdentity k l) ≠ 0 := by
    rintro k ⟨l, hl⟩
    exact ⟨l, fun h => hl (by rw [← hWMemM, h, map_zero])⟩
  have hUnivGtGood : ∃ t, Q.supportLeLog S wittVectorLow t ≠ 0 := by
    obtain ⟨t, ht⟩ := hgood
    obtain ⟨t', h⟩ := (hvalImpl ⊤).1 t
    refine ⟨t', fun h0 => ht ?_⟩
    rw [h0, map_zero] at h
    exact (Valuation.zero_iff _).1 (le_antisymm h zero_le)
  refine ⟨hptImpl, ?_, fun O => ?_⟩
  · intro i
    fin_cases i
    · exact hNeInProof 0 (lenNeZero_2 withTopInProof_4 _ h₁' hn₁ hnum)
    · exact hNeInProof 1 (lenNeZero_2 withTopInProof_4 _ h₁ hn₁ hden)
    · exact hNeInProof 2 (lenNeZero_2 withTopInProof_4 _ h₂' hn₂ hUnivGtGood)
    · exact hNeInProof 3 (lenNeZero_2 withTopInProof_4 _ h₂ hn₂ hgood)
    · obtain ⟨p, hp, hp0⟩ := (hQ.point L' _ hptImpl).2.2.1 _ (hQ.point L' _ hptImpl).1
      refine ⟨⟨p, by omega⟩, ?_⟩
      show ρ₀ (arithmeticCone_4 u len ⟨p, _⟩) ≠ 0
      rw [fIdentity u (by omega) p, hLen_6, System.pow, ite_eq_left (hQ.weights.2.2 p hp)]
      exact pow_ne_zero _ hp0
  obtain ⟨O', rfl⟩ := comapEqW_2 (algebraMap L' (AlgebraicClosure L')) O
  obtain ⟨hgb, hbelow, hFinitePlace_11⟩ := hvalImpl O'
  have hvImpl := comapIffValuation_32 (algebraMap L' (AlgebraicClosure L')) O'
  refine ⟨fun l => ?_, fun hspImpl => ⟨fun a => ?_, ?_⟩⟩
  · have h := (valuationIff_65 withTopInProof_4 O' (Q.algebIdentity S wittVectorLow) (Q.supportLeLog S wittVectorLow) 1 h₂ h₂' hn₂).2
      (fun t => by simpa using hgb t)
    obtain ⟨l', hl'⟩ := h l
    refine ⟨l', (hvImpl _ _).2 ?_⟩
    rw [hPowIdentity_11, hw2Impl, hWMemM 3, hWMemM 2]
    simp only [one_pow, one_mul] at hl'
    exact hl'
  all_goals
    have hs := ((hRootInProof_3 Q L' _ (algebraMap L' (AlgebraicClosure L')) (ρ₀ ∘ x')).2.2 hspImpl).2.2 O'
  · rw [← hs.1 a, hAevalEqRange, hbelow, System.existsLogCard, pow_mul]
    simp_rw [hvImpl, hw0, hw1, hWMemM]
    have h := valuationIff_65 withTopInProof_4 O' (Q.den wittVectorLow) (Q.ackBound wittVectorLow)
      (algebraMap L' (AlgebraicClosure L') a ^ Q.W) h₁ h₁' hn₁
    simp only [map_mul, map_pow, hWMemM] at h ⊢
    exact h.symm
  · rw [← hs.2, hAevalEqRange, hFinitePlace_11, iffExistsMaxElim, iffExistsMaxElim]
    simp_rw [hvImpl, hw2Impl, hPowIdentity_11, hWMemM]
    have h := valuationIff_65 withTopInProof_4 O' (Q.supportLeLog S wittVectorLow) (Q.algebIdentity S wittVectorLow) 1 h₂' h₂ hn₂
    simp only [one_pow, one_mul] at h
    exact h.symm

end Arithmetic.MilnorWood.Cone
