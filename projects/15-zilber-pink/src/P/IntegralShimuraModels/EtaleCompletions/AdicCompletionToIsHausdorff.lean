import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.E
open Ideal (span)
open Ideal.Quotient (mk mk_surjective eq_zero_iff_mem)
open scoped TensorProduct

abbrev I (p : ℕ) (A : Type) [CommRing A] : Ideal A := span {(p : A)}
variable {p : ℕ} {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
def RangeIsAlgClosedCondition (p : ℕ) (A : Type) [CommRing A] : Prop := IsRegular (p : A) ∧ IsAdicComplete (I p A) A
def Et (p : ℕ) (η : R →+* S) : Prop := ∃ f : R ⧸ I p R →+* S ⧸ I p S, f.Etale ∧ f.comp (mk _) = (mk _).comp η
def subsemiringDep (p : ℕ) (φ : T →+* S) : Prop := (∀ s, ∃ z w, s = φ z + p * w) ∧ ∀ z, (p : S) ∣ φ z → (p : T) ∣ z
class OutSurjectiveEtaleAdicCompletion : Prop where
  out : ∀ {A A' S : Type} [CommRing A] [CommRing A'] [CommRing S] (q : A →+* A'), Function.Surjective q → ∀ f : A' →+* S, f.Etale →
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra A T) (c : T →+* S), Algebra.Etale A T ∧ Function.Surjective c ∧
      c.comp (algebraMap A T) = f.comp q ∧ RingHom.ker c ≤ (RingHom.ker q).map (algebraMap A T)

theorem iffIdealMemSpanSingleton {x : A} : x ∈ I p A ↔ (p : A) ∣ x := Ideal.mem_span_singleton
theorem pm : (p : A) ∈ I p A := iffIdealMemSpanSingleton.2 dvd_rfl
theorem matrixIdentity_91 {x : A} : mk (I p A) x = 0 ↔ (p : A) ∣ x := eq_zero_iff_mem.trans iffIdealMemSpanSingleton
theorem subIff_22 {x y : A} : mk (I p A) x = mk (I p A) y ↔ (p : A) ∣ x - y := Ideal.Quotient.eq.trans iffIdealMemSpanSingleton
theorem natDegreeBound (f : A →+* B) {x : A} (h : (p : A) ∣ x) : (p : B) ∣ f x := map_natCast f p ▸ map_dvd f h
theorem idealMapSpanEq (f : A →+* B) : (I p A).map f = I p B := by rw [Ideal.map_span, Set.image_singleton, map_natCast]
theorem valuationBound_7 {J : Ideal A} (h : (p : A) ∈ J) : (p : A ⧸ J) = 0 := by rw [← map_natCast (mk J), eq_zero_iff_mem.2 h]
theorem isHausdorff {J : Ideal A} (h : IsHausdorff J A) {x : A} (d : ∀ n, x ∈ J ^ n) : x = 0 :=
  h.haus x fun n => by simpa [SModEq.zero] using d n
theorem xEqZero_17 {J : Ideal A} (h : IsHausdorff J A) (m : (p : A) ∈ J) {x : A} (d : ∀ n, (p : A) ^ n ∣ x) : x = 0 :=
  isHausdorff h fun n => Ideal.mem_of_dvd _ (d n) (Ideal.pow_mem_pow m n)
theorem RangeIsAlgClosedCondition.isHausdorff (h : RangeIsAlgClosedCondition p A) : IsHausdorff (I p A) A := h.2.toIsHausdorff
theorem mvPolynomialIdentity {J : Ideal A} (h : IsAdicComplete J A) {x : A} (u : IsUnit (mk J x)) : IsUnit x :=
  haveI := isLocalHom_of_le_jacobson_bot J (IsAdicComplete.le_jacobson_bot J)
  IsUnit.of_map _ _ u

def polynomialIdentity (p : ℕ) (f : A →+* B) : A ⧸ I p A →+* B ⧸ I p B :=
  Ideal.Quotient.lift _ ((mk _).comp f) fun _ h => matrixIdentity_91.2 (natDegreeBound f (iffIdealMemSpanSingleton.1 h))
theorem polynomialIdentityIdentity_57 (f : A →+* B) (g : B →+* T) : polynomialIdentity p (g.comp f) = (polynomialIdentity p g).comp (polynomialIdentity p f) := Ideal.Quotient.ringHom_ext rfl
theorem polynomialIdentityIff {η : R →+* S} : Et p η ↔ (polynomialIdentity p η).Etale :=
  ⟨fun ⟨f, a, b⟩ => (Ideal.Quotient.ringHom_ext b : f = polynomialIdentity p η) ▸ a, fun h => ⟨_, h, rfl⟩⟩
theorem Et.comp {f : A →+* B} {g : B →+* T} (a : Et p f) (b : Et p g) : Et p (g.comp f) :=
  polynomialIdentityIff.2 (polynomialIdentityIdentity_57 f g ▸ RingHom.Etale.stableUnderComposition _ _ (polynomialIdentityIff.1 a) (polynomialIdentityIff.1 b))
theorem equivEqZero {f : A →+* B} {g : B →+* T} (a : f.Etale) (b : (g.comp f).Etale) : g.Etale := by
  algebraize [f, g, g.comp f]
  exact Algebra.Etale.of_restrictScalars A B T
theorem Et.renameToRingHom {f : A →+* B} {g : B →+* T} (a : Et p f) (b : Et p (g.comp f)) : Et p g :=
  polynomialIdentityIff.2 (equivEqZero (polynomialIdentityIff.1 a) (polynomialIdentityIdentity_57 f g ▸ polynomialIdentityIff.1 b))
theorem subsemiringDepIffMvPolynomial {φ : T →+* S} : subsemiringDep p φ ↔ Function.Bijective (polynomialIdentity p φ) := by
  refine ⟨fun h => ⟨(injective_iff_map_eq_zero _).2 fun a e => ?_, fun s => ?_⟩, fun h => ⟨fun s => ?_, fun z d => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := mk_surjective a
    exact matrixIdentity_91.2 (h.2 a (matrixIdentity_91.1 e))
  · obtain ⟨s, rfl⟩ := mk_surjective s
    obtain ⟨z, w, rfl⟩ := h.1 s
    exact ⟨mk _ z, (subIff_22.2 ⟨w, add_sub_cancel_left _ _⟩).symm⟩
  · obtain ⟨z, e⟩ := h.2 (mk _ s)
    obtain ⟨z, rfl⟩ := mk_surjective z
    obtain ⟨w, e⟩ := subIff_22.1 e.symm
    exact ⟨z, w, eq_add_of_sub_eq' e⟩
  · exact matrixIdentity_91.1 ((injective_iff_map_eq_zero _).1 h.1 _ (matrixIdentity_91.2 d))
theorem subsemiringDep.etaleLam {φ : T →+* S} (h : subsemiringDep p φ) : Et p φ := polynomialIdentityIff.2 (.of_bijective (subsemiringDepIffMvPolynomial.1 h))
theorem isIntegralInProof_25 [Algebra R T] [Algebra.Etale R T] : Et p (algebraMap R T) := by
  have : Algebra.Etale (R ⧸ I p R) (T ⧸ (I p R).map (algebraMap R T)) :=
    .of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor T (I p R)).symm
  exact ⟨(Ideal.quotEquivOfEq (idealMapSpanEq _)).toRingHom.comp (algebraMap _ (T ⧸ (I p R).map (algebraMap R T))),
    RingHom.Etale.stableUnderComposition _ _ (RingHom.etale_algebraMap.2 this) (.of_bijective (RingEquiv.bijective _)), rfl⟩

theorem charpolyIdentity {φ : T →+* S} (s : ∀ r, ∃ z w, r = φ z + p * w) (n : ℕ) (r : S) : ∃ z w, r = φ z + p ^ n * w := by
  induction n with
  | zero => exact ⟨0, r, by simp⟩
  | succ n ih =>
    obtain ⟨z, w, rfl⟩ := ih
    obtain ⟨z', w, rfl⟩ := s w
    exact ⟨z + p ^ n * z', w, by simp only [map_add, map_mul, map_pow, map_natCast]; ring⟩
theorem powDvdZ {φ : T →+* S} (reg : IsRegular (p : S)) (i : ∀ z, (p : S) ∣ φ z → (p : T) ∣ z) (n : ℕ) :
    ∀ z, (p : S) ^ n ∣ φ z → (p : T) ^ n ∣ z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rintro z ⟨w, e⟩
    obtain ⟨z, rfl⟩ := i z ⟨p ^ n * w, by rw [e]; ring⟩
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at e
    exact pow_succ' (p : T) n ▸ mul_dvd_mul_left _ (ih z ⟨w, reg.1 e⟩)
theorem valuationBound_4 {φ : T →+* S} (s : ∀ r, ∃ z w, r = φ z + p * w) {J : Ideal B} (h : IsHausdorff J B) (m : (p : B) ∈ J) (D : S →+ B)
    (e : ∀ z, D (φ z) = 0) (r : S) : D r = 0 := xEqZero_17 h m fun n => by
  obtain ⟨z, w, rfl⟩ := charpolyIdentity s n r
  exact ⟨D w, by rw [map_add, e, zero_add, ← Nat.cast_pow, ← Nat.cast_pow, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]⟩
theorem fIdentity {φ : T →+* S} (s : ∀ r, ∃ z w, r = φ z + p * w) {J : Ideal B} (h : IsHausdorff J B) (m : (p : B) ∈ J) {g g' : S →+* B}
    (e : g.comp φ = g'.comp φ) : g = g' := RingHom.ext fun r => sub_eq_zero.1
  (valuationBound_4 s h m (g.toAddMonoidHom - g'.toAddMonoidHom) (fun z => sub_eq_zero.2 (DFunLike.congr_fun e z)) r)
theorem isAdicCompleteInProof_6 {J : Ideal B} {n : ℕ} (h : J ^ n = ⊥) : IsAdicComplete J B where
  haus' x d := by simpa [SModEq.zero, h] using d n
  prec' f c := ⟨f n, fun k => (le_total k n).elim c fun l => by
    have := c l
    rw [h, Submodule.bot_smul, SModEq.bot] at this
    rw [this]⟩
theorem isAdicCompleteInProof_9 (J : Ideal B) (n : ℕ) : IsAdicComplete (J.map (mk (J ^ n))) (B ⧸ J ^ n) :=
  isAdicCompleteInProof_6 (n := n) (by rw [← Ideal.map_pow, Ideal.map_quotient_self])
theorem cardEqAlgebraMap (f : T →+* S) (s : Function.Surjective f) (g : T →+* B) (h : ∀ z, f z = 0 → g z = 0) : ∃ k : S →+* B, k.comp f = g :=
  ⟨_, f.liftOfSurjective_comp s ⟨g, h⟩⟩
theorem castSuccEqLast {φ : T →+* S} (reg : IsRegular (p : S)) (i : subsemiringDep p φ) {J : Ideal B} (h : IsAdicComplete J B) (m : (p : B) ∈ J)
    (ψ : T →+* B) : ∃! g : S →+* B, g.comp φ = ψ := by
  have : ∀ n, ∃ g : S →+* B ⧸ J ^ n, g.comp φ = (mk _).comp ψ := fun n =>
    (cardEqAlgebraMap ((mk (span {(p : S) ^ n})).comp φ) (fun r => by
      obtain ⟨r, rfl⟩ := mk_surjective r
      obtain ⟨z, w, rfl⟩ := charpolyIdentity i.1 n r
      exact ⟨z, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨w, add_sub_cancel_left _ _⟩)).symm⟩)
      ((mk (J ^ n)).comp ψ) fun z d => eq_zero_iff_mem.2 (by
        obtain ⟨w, rfl⟩ := powDvdZ reg i.2 n z (Ideal.mem_span_singleton.1 (eq_zero_iff_mem.1 d))
        rw [map_mul, map_pow, map_natCast]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow m n))).elim fun k e => ⟨k.comp (mk _), e⟩
  choose g hg using this
  have c : ∀ {a b : ℕ} (l : a ≤ b), (Ideal.Quotient.factorPow J l).comp (g b) = g a := fun l =>
    fIdentity i.1 (isAdicCompleteInProof_9 J _).toIsHausdorff (map_natCast (mk (J ^ _)) p ▸ Ideal.mem_map_of_mem _ m) (by rw [RingHom.comp_assoc, hg, hg]; rfl)
  have e : (IsAdicComplete.liftRingHom J g c).comp φ = ψ := RingHom.ext fun z => sub_eq_zero.1 (isHausdorff h.toIsHausdorff fun n =>
    Ideal.Quotient.eq.1 ((IsAdicComplete.mk_liftRingHom J g c n _).trans (DFunLike.congr_fun (hg n) z)))
  exact ⟨_, e, fun y e' => fIdentity i.1 h.toIsHausdorff m (e'.trans e.symm)⟩

theorem tendstoGtCompletion (reg : IsRegular (p : T)) : ∃ (B : Type) (_ : CommRing B) (i : T →+* B), RangeIsAlgClosedCondition p B ∧ subsemiringDep p i := by
  have fg : (I p T).FG := Submodule.fg_span_singleton _
  have c := AdicCompletion.isAdicComplete_self _ fg
  have k := AdicCompletion.ker_evalOneₐ_eq_map _ fg
  rw [idealMapSpanEq] at c k
  have s : ∀ r, ∃ z w, r = algebraMap T (AdicCompletion (I p T) T) z + p * w := fun r => by
    obtain ⟨z, e⟩ := mk_surjective (AdicCompletion.evalOneₐ _ r)
    obtain ⟨w, e⟩ := iffIdealMemSpanSingleton.1 (k.le (show AdicCompletion.evalOneₐ _ (r - algebraMap T _ z) = 0 by
      rw [map_sub, AlgHom.commutes, ← e]; exact sub_self _))
    exact ⟨z, w, eq_add_of_sub_eq' e⟩
  refine ⟨AdicCompletion (I p T) T, inferInstance, algebraMap T _, ⟨isRegular_iff_mem_nonZeroDivisors.2
    (mem_nonZeroDivisors_iff_left.2 fun x e => xEqZero_17 (p := p) c.toIsHausdorff pm fun n => ?_), c⟩,
    s, fun z d => matrixIdentity_91.1 (((AdicCompletion.evalOneₐ (I p T)).commutes z).symm.trans (k.ge (iffIdealMemSpanSingleton.2 d)))⟩
  obtain ⟨z, w, rfl⟩ := charpolyIdentity s n x
  have := congrArg (AdicCompletion.evalₐ (I p T) (n + 1)) e
  rw [mul_add, ← mul_assoc, ← pow_succ', map_add, map_mul, map_mul, map_pow, map_natCast, AlgHom.commutes, map_zero,
    ← map_natCast (mk (I p T ^ (n + 1))), ← map_pow, eq_zero_iff_mem.2 (Ideal.pow_mem_pow pm _), zero_mul, add_zero,
    Ideal.Quotient.algebraMap_eq, ← map_mul, eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
  obtain ⟨v, e⟩ := this
  rw [pow_succ', mul_assoc] at e
  rw [reg.1 e, map_mul, map_pow, map_natCast, ← mul_add]
  exact dvd_mul_right _ _
theorem isRegularAlgebraMap [Algebra A T] [Module.Flat A T] {a : A} (h : IsRegular a) : IsRegular (algebraMap A T a) :=
  (Commute.isRegular_iff (Commute.all _)).2 (IsSMulRegular.of_flat (S := T) h.1)

theorem inlEqOne (f : R →+* S) (h : f.Etale) : ∃ (n : ℕ) (a b : Fin n → S), ∑ l, a l * b l = 1 ∧
    ∀ (T : Type) [CommRing T] (x y : S →+* T), x.comp f = y.comp f → ∀ s, (∑ l, x (a l) * y (b l)) * (x s - y s) = 0 := by
  algebraize [f]
  obtain ⟨t, t1, t2⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := R) (S := S)).1 inferInstance
  obtain ⟨n, a, b, rfl⟩ := t.exists_sum_tmul_eq
  refine ⟨n, a, b, by simpa using t2, fun T _ x y e s => ?_⟩
  letI := (x.comp f).toAlgebra
  have := congrArg (Algebra.TensorProduct.productMap (⟨x, fun _ => rfl⟩ : S →ₐ[R] T) ⟨y, fun r => (DFunLike.congr_fun e r).symm⟩) (t1 s)
  simp only [map_mul, map_sub, map_sum, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul, mul_one, map_zero, AlgHom.coe_mk] at this
  linear_combination -this

variable [OutSurjectiveEtaleAdicCompletion]
theorem cardIdentity {η : R →+* S} (c : IsAdicComplete (I p S) S) (h : Et p η) : ∃ (T : Type) (_ : CommRing T) (_ : Algebra R T) (φ : T →+* S),
    Algebra.Etale R T ∧ φ.comp (algebraMap R T) = η ∧ subsemiringDep p φ := by
  obtain ⟨T, _, _, k, _, k1Impl, k2Impl, k3⟩ := OutSurjectiveEtaleAdicCompletion.out (mk _) mk_surjective _ (polynomialIdentityIff.1 h)
  rw [Ideal.mk_ker, idealMapSpanEq] at k3
  letI := η.toAlgebra
  obtain ⟨φ, e⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := R) (I := I p S) ⟨k, DFunLike.congr_fun k2Impl⟩
  replace e : ∀ z, mk _ (φ z) = k z := DFunLike.congr_fun e
  refine ⟨T, _, _, φ, ‹_›, φ.comp_algebraMap, fun s => ?_, fun z d => iffIdealMemSpanSingleton.1 (k3 ((e z).symm.trans (matrixIdentity_91.2 d)))⟩
  obtain ⟨z, e'⟩ := k1Impl (mk _ s)
  obtain ⟨w, e'⟩ := subIff_22.1 ((e z).trans e').symm
  exact ⟨z, w, eq_add_of_sub_eq' e'⟩
theorem toPIdentity {η : R →+* S} (c : IsAdicComplete (I p S) S) (h : Et p η) {J : Ideal B} (hJImpl : IsHausdorff J B) (m : (p : B) ∈ J)
    {g g' : S →+* B} (e : g.comp η = g'.comp η) (e' : ∀ s, g s - g' s ∈ J) : g = g' := by
  obtain ⟨T, _, _, φ, _, rfl, i⟩ := cardIdentity c h
  letI := (g.comp (φ.comp (algebraMap R T))).toAlgebra
  exact fIdentity i.1 hJImpl m (congrArg AlgHom.toRingHom (Algebra.FormallyUnramified.ext_of_iInf (R := R) (g₁ := ⟨g.comp φ, fun _ => rfl⟩)
    (g₂ := ⟨g'.comp φ, fun r => (DFunLike.congr_fun e r).symm⟩) J (by simpa using hJImpl.iInf_pow_smul) fun z => Ideal.Quotient.eq.2 (e' _)))
theorem analyticAtIdentity {η : R →+* S} (c : RangeIsAlgClosedCondition p S) (h : Et p η) {J : Ideal B} (hJImpl : IsAdicComplete J B) (m : (p : B) ∈ J) (x : R →+* B)
    (y : S →+* B ⧸ J) (e : y.comp η = (mk J).comp x) : ∃! y' : S →+* B, (mk J).comp y' = y ∧ y'.comp η = x := by
  refine existsUnique_of_exists_of_unique ?_ fun g g' a b => toPIdentity c.2 h hJImpl.toIsHausdorff m (a.2.trans b.2.symm) fun s =>
    Ideal.Quotient.eq.1 (DFunLike.congr_fun (a.1.trans b.1.symm) s)
  obtain ⟨T, _, _, φ, _, rfl, i⟩ := cardIdentity c.2 h
  letI := x.toAlgebra
  obtain ⟨ψ, e'⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := R) (I := J) ⟨y.comp φ, DFunLike.congr_fun e⟩
  obtain ⟨g, a, -⟩ := castSuccEqLast c.1 i hJImpl m (ψ : T →+* B)
  exact ⟨g, fIdentity i.1 (IsHausdorff.bot _) (valuationBound_7 m) (by rw [RingHom.comp_assoc, a]; exact congrArg AlgHom.toRingHom e'),
    by rw [← RingHom.comp_assoc, a]; exact ψ.comp_algebraMap⟩
theorem ex (f : A ⧸ I p A →+* T) (reg : IsRegular (p : A)) (h : f.Etale) : ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (q : B →+* T),
    RangeIsAlgClosedCondition p B ∧ Function.Surjective q ∧ RingHom.ker q = I p B ∧ q.comp i = f.comp (mk _) := by
  obtain ⟨C, _, _, k, _, k1Impl, k2Impl, k3⟩ := OutSurjectiveEtaleAdicCompletion.out (mk _) mk_surjective _ h
  rw [Ideal.mk_ker, idealMapSpanEq] at k3
  obtain ⟨B, _, i, b, c⟩ := tendstoGtCompletion (map_natCast (algebraMap A C) p ▸ isRegularAlgebraMap reg)
  have z : (p : T) = 0 := by rw [← map_natCast f, valuationBound_7 pm, map_zero]
  obtain ⟨q, rfl, -⟩ := castSuccEqLast b.1 c (IsAdicComplete.bot T) z k
  refine ⟨B, _, i.comp (algebraMap A C), q, b, .of_comp k1Impl, le_antisymm (fun s e => ?_)
    ((Ideal.span_singleton_le_iff_mem _).2 ((map_natCast q p).trans z)), k2Impl⟩
  obtain ⟨a, w, rfl⟩ := c.1 s
  rw [RingHom.mem_ker, map_add, map_mul, map_natCast, z, zero_mul, add_zero] at e
  exact iffIdealMemSpanSingleton.2 (dvd_add (natDegreeBound i (iffIdealMemSpanSingleton.1 (k3 e))) (dvd_mul_right _ _))
theorem toAffinePoint {η : R →+* S} (c : RangeIsAlgClosedCondition p S) (h : Et p η) (x : R →+* A) (reg : IsRegular (p : A)) : ∃ (B : Type) (_ : CommRing B) (i : A →+* B)
    (y : S →+* B), RangeIsAlgClosedCondition p B ∧ Et p i ∧ y.comp η = i.comp x ∧ ∀ (T : Type) [CommRing T] (u : A →+* T) (v : S →+* T),
      IsAdicComplete (I p T) T → v.comp η = u.comp x → ∃! w : B →+* T, w.comp i = u ∧ w.comp y = v := by
  obtain ⟨C, _, _, φ, _, rfl, i⟩ := cardIdentity c.2 h
  letI := x.toAlgebra
  obtain ⟨B, _, k, b, d⟩ := tendstoGtCompletion (map_natCast (algebraMap A (A ⊗[R] C)) p ▸ isRegularAlgebraMap reg)
  obtain ⟨y, a, -⟩ := castSuccEqLast c.1 i b.2 pm (k.comp Algebra.TensorProduct.includeRight.toRingHom)
  refine ⟨B, _, k.comp (algebraMap A _), y, b, isIntegralInProof_25.comp d.etaleLam, ?_, fun T _ u v t e => ?_⟩
  · rw [← RingHom.comp_assoc, a]
    exact RingHom.ext fun r => congrArg k (Algebra.TensorProduct.includeRight.commutes r)
  letI := (u.comp x).toAlgebra
  obtain ⟨w, e1, -⟩ := castSuccEqLast b.1 d t pm (Algebra.TensorProduct.productMap (⟨u, fun _ => rfl⟩ : A →ₐ[R] T)
    ⟨v.comp φ, DFunLike.congr_fun e⟩).toRingHom
  refine existsUnique_of_exists_of_unique ⟨w, ?_, fIdentity i.1 t.toIsHausdorff pm ?_⟩ fun w w' a1 a2 => fIdentity d.1 t.toIsHausdorff pm ?_
  · rw [← RingHom.comp_assoc, e1]; ext; simp
  · rw [RingHom.comp_assoc, a, ← RingHom.comp_assoc, e1]; ext; simp
  · refine Algebra.TensorProduct.ringHom_ext (a1.1.trans a2.1.symm) ?_
    rw [RingHom.comp_assoc, RingHom.comp_assoc, ← a, ← RingHom.comp_assoc, ← RingHom.comp_assoc, a1.2, a2.2]

end PureShimura.PadicEtaleCharts.E
