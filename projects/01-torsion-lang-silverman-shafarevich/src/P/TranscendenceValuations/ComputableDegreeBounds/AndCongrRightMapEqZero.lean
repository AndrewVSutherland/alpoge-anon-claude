import P.ShafarevichVarieties.EffectiveSzpiroAndCount.HeightTransfer
set_option autoImplicit false

namespace SmoothHypersurfaces.EffectiveFormImpl
open MvPolynomial
namespace fEqFinrank
variable {ι κ K L : Type} [Field K] [Field L] (φ : K →+* L) {b c p : ℕ} {y : ι → K}

theorem ev (y : ι → K) (P : MvPolynomial ι ℤ) : aeval (φ ∘ y) P = φ (aeval y P) := (comp_aeval_apply y φ.toIntAlgHom P).symm

theorem evalInProof (u : Fin p → K) (v : Fin p → Fin p → K) : arithmeticEqMvPolynomial (φ ∘ u) (fun a i => φ (v a i)) = φ (arithmeticEqMvPolynomial u v) := by
  rw [arithmeticEqMvPolynomial, arithmeticEqMvPolynomial, RingHom.map_det]
  congr 1
  ext a i
  exact (map_div₀ φ _ _).symm

theorem factorialBoundIdentity (s ξ : K) (τ u : Fin p → K) (k : Option (Fin p) ⊕ Option (Fin p ⊕ Fin p)) : factorialBound (φ s) (φ ∘ τ) (φ ∘ u) (φ ξ) k = φ (factorialBound s τ u ξ k) := by
  rcases k with (_ | k) | _ | k | k <;> simp [factorialBound]

theorem elimIdentity_3 (u : K) (τ : ι → K) : (fun o : Option ι => o.elim (φ u) (φ ∘ τ)) = φ ∘ fun o : Option ι => o.elim u τ :=
  _root_.funext fun o => by cases o <;> rfl

variable [Fintype ι]

theorem maximalIdealEqOne {t : L} (h : Val b (φ ∘ y) t) : ∃ s, φ s = t := h.elim fun P q => ⟨_, (ev φ y P).symm.trans q.2⟩

theorem val {t : K} : Val b (φ ∘ y) (φ t) ↔ Val b y t := exists_congr fun P => and_congr_right' (by rw [ev, φ.injective.eq_iff])

theorem algebraMapIdentity_47 {t : L} (h : ValCondition b (φ ∘ y) t) : ∃ s, φ s = t := by
  obtain ⟨s, n, u, v⟩ := h
  obtain ⟨s, rfl⟩ := maximalIdealEqOne φ u
  obtain ⟨r, e⟩ := maximalIdealEqOne φ v
  exact ⟨r / s, by rw [map_div₀, e, mul_div_cancel_left₀ _ n]⟩

theorem isHomogeneousEqEval {t : K} : ValCondition b (φ ∘ y) (φ t) ↔ ValCondition b y t := by
  refine ⟨fun ⟨s, n, u, v⟩ => ?_, fun ⟨s, n, u, v⟩ => ⟨φ s, (map_ne_zero φ).2 n, (val φ).2 u, by rw [← map_mul]; exact (val φ).2 v⟩⟩
  obtain ⟨r, rfl⟩ := maximalIdealEqOne φ u
  exact ⟨r, (map_ne_zero φ).1 n, (val φ).1 u, (val φ).1 (by rw [map_mul]; exact v)⟩

theorem vanishingIdealIff (t : K) : AlgImpl b (φ ∘ y) (φ t) ↔ AlgImpl b y t := by
  have s : ∀ a : Fin b → K, ∑ k, φ (a k) * φ t ^ (k : ℕ) = 0 ↔ ∑ k, a k * t ^ (k : ℕ) = 0 := fun a => by
    simp only [← map_pow, ← map_mul, ← map_sum, map_eq_zero]
  refine ⟨fun ⟨a, n, u, v⟩ => ?_, fun ⟨a, n, u, v⟩ => ⟨fun k => φ (a k), fun z => n (_root_.funext fun k => (map_eq_zero φ).1 (congrFun z k)),
    fun k => (val φ).2 (u k), (s a).2 v⟩⟩
  choose r hr using fun k => maximalIdealEqOne φ (u k)
  obtain rfl : (fun k => φ (r k)) = a := _root_.funext hr
  exact ⟨r, fun z => n (_root_.funext fun k => (congrArg φ (congrFun z k)).trans (map_zero φ)), fun k => (val φ).1 (u k), (s r).1 v⟩

theorem adjoinIffSubmodule : LeadInlCarrier b (φ ∘ y) ↔ LeadInlCarrier b y := forall_congr' fun P => by rw [ev, map_eq_zero]

theorem existsElimIdentityMapDiv {u : K} {v : ι → L} (h : SubmonoidMatrixSubmoduleIdealData b (φ ∘ y) (φ u) v) (a : ι) : ∃ s, φ s = v a := by
  obtain ⟨R, -, -, n, e⟩ := h
  have e := e a
  rw [elimIdentity_3, ev] at n
  rw [elimIdentity_3, ev, ev] at e
  exact ⟨_, (map_div₀ φ _ _).trans ((div_eq_iff n).2 ((map_neg φ _).trans (neg_eq_of_add_eq_zero_right e)))⟩

theorem pNeNatDegree {u : K} {v : ι → K} : SubmonoidMatrixSubmoduleIdealData b (φ ∘ y) (φ u) (fun a => φ (v a)) ↔ SubmonoidMatrixSubmoduleIdealData b y u v := exists_congr fun R => by
  rw [elimIdentity_3]
  simp only [ev, ← map_mul, ← map_add, map_eq_zero, map_ne_zero]

theorem evalEqFderiv {y' : ι → L} {h h' : Fin c → κ → K} {H H' : Fin c → κ → L} (e0 : ∀ i, y' i = φ (y i)) (e1 : ∀ j k, H j k = φ (h j k)) (e2 : ∀ j k, H' j k = φ (h' j k)) :
    MvPolynomialSubmoduleSubgroupData b y' H H' ↔ MvPolynomialSubmoduleSubgroupData b y h h' := by
  refine forall_congr' fun k => exists_congr fun N => and_congr_right' (and_congr_right' ?_)
  have e : Sum.elim y' (Sum.elim (fun j => H j (k j)) fun j => H' j (k j)) = φ ∘ Sum.elim y (Sum.elim (fun j => h j (k j)) fun j => h' j (k j)) :=
    _root_.funext fun s => by rcases s with s | s | s; exacts [e0 s, e1 s _, e2 s _]
  have s : ∀ Q : Fin c → K, (N : L) = ∑ j, H j (k j) * φ (Q j) ↔ (N : K) = ∑ j, h j (k j) * Q j := fun Q => by
    rw [← φ.injective.eq_iff, map_natCast, map_sum]
    simp only [e1, map_mul]
  rw [e]
  refine ⟨fun ⟨Q, u, v⟩ => ?_, fun ⟨Q, u, v⟩ => ⟨fun j => φ (Q j), fun j => (val φ).2 (u j), (s Q).2 v⟩⟩
  choose r hr using fun j => maximalIdealEqOne φ (u j)
  obtain rfl : (fun j => φ (r j)) = Q := _root_.funext hr
  exact ⟨r, fun j => (val φ).1 (u j), (s r).1 v⟩

end fEqFinrank
open fEqFinrank

theorem heightTransfer_2 : HeightTransferImpl := by
  intro ι K L _ _ _ φ E b p y
  have z : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  have j0Impl : ∀ (u : Fin p → K) (v : Fin p → Fin p → K), arithmeticEqMvPolynomial (φ ∘ u) (fun a i => φ (v a i)) ≠ 0 ↔ arithmeticEqMvPolynomial u v ≠ 0 := fun u v => by rw [evalInProof, z]
  have e1 : ∀ (u τ : Fin p → K) (v : Fin p → Fin p → K) (m : ℕ) (f : K) (i : Option (Fin p)),
      arithmeticEqMvPolynomial (φ ∘ u) (fun a i => φ (v a i)) ^ m / φ f / i.elim 1 (φ ∘ τ) = φ (arithmeticEqMvPolynomial u v ^ m / f / i.elim 1 τ) := fun u τ v m f i => by
    rw [evalInProof]
    cases i <;> simp
  have e2 : ∀ (u τ : Fin p → K) (v : Fin p → Fin p → K) (m : ℕ) (f ξ : K) k,
      factorialBound ((arithmeticEqMvPolynomial (φ ∘ u) (fun a i => φ (v a i)) * φ ξ) ^ m / φ f) (φ ∘ τ) (φ ∘ u) (φ ξ) k = φ (factorialBound ((arithmeticEqMvPolynomial u v * ξ) ^ m / f) τ u ξ k) := fun u τ v m f ξ k => by
    rw [evalInProof, ← map_mul, ← map_pow, ← map_div₀, factorialBoundIdentity]
  have e3Impl : ∀ (ξ : K) (k : Option (Fin p) ⊕ Option (Fin p ⊕ Fin p)),
      Sum.elim (fun _ => 0) (fun _ => (φ ξ)⁻¹) k = φ (Sum.elim (fun _ => 0) (fun _ => ξ⁻¹) k) := fun ξ k => by cases k <;> simp
  refine ⟨vanishingIdealIff φ, fun τ' => ⟨fun ⟨c, lc, m, lm, u', v', finiteIndexInProof, f', h1, h2, h3, h4, h5, h6Impl, h7⟩ => ?_, ?_⟩⟩
  · choose τ hτ using fun a => algebraMapIdentity_47 φ (h4 a).2
    obtain rfl : φ ∘ τ = τ' := _root_.funext hτ
    obtain ⟨f, rfl⟩ := algebraMapIdentity_47 φ h3
    choose ξ hξ using fun j => algebraMapIdentity_47 φ (h5 j).2.2.1
    obtain rfl : (fun j => φ (ξ j)) = finiteIndexInProof := _root_.funext hξ
    choose u hu using fun j i => algebraMapIdentity_47 φ ((h5 j).2.2.2 i).1
    obtain rfl : (fun j => φ ∘ u j) = u' := _root_.funext fun j => _root_.funext (hu j)
    choose v hvImpl using fun j a i => existsElimIdentityMapDiv φ (u := u j i) ((h5 j).2.2.2 i).2 a
    obtain rfl : (fun j a i => φ (v j a i)) = v' := _root_.funext fun j => _root_.funext fun a => _root_.funext (hvImpl j a)
    exact ⟨τ, rfl, c, lc, m, lm, u, v, ξ, f, (adjoinIffSubmodule φ).1 h1, z.1 h2, (isHomogeneousEqEval φ).1 h3, fun a => ⟨z.1 (h4 a).1, (isHomogeneousEqEval φ).1 (h4 a).2⟩,
      fun j => ⟨z.1 (h5 j).1, (j0Impl _ _).1 (h5 j).2.1, (isHomogeneousEqEval φ).1 (h5 j).2.2.1, fun i => ⟨(isHomogeneousEqEval φ).1 ((h5 j).2.2.2 i).1, (pNeNatDegree φ).1 ((h5 j).2.2.2 i).2⟩⟩,
      (evalEqFderiv φ (fun _ => (map_zero φ).symm) (fun j => e1 (u j) τ (v j) m f) fun _ _ => (map_zero φ).symm).1 h6Impl,
      (evalEqFderiv φ (fun _ => rfl) (fun j => e2 (u j) τ (v j) m f (ξ j)) fun j => e3Impl (ξ j)).1 h7⟩
  · rintro ⟨τ, rfl, c, lc, m, lm, u, v, ξ, f, h1, h2, h3, h4, h5, h6Impl, h7⟩
    exact ⟨c, lc, m, lm, fun j => φ ∘ u j, fun j a i => φ (v j a i), fun j => φ (ξ j), φ f, (adjoinIffSubmodule φ).2 h1, z.2 h2, (isHomogeneousEqEval φ).2 h3,
      fun a => ⟨z.2 (h4 a).1, (isHomogeneousEqEval φ).2 (h4 a).2⟩,
      fun j => ⟨z.2 (h5 j).1, (j0Impl _ _).2 (h5 j).2.1, (isHomogeneousEqEval φ).2 (h5 j).2.2.1, fun i => ⟨(isHomogeneousEqEval φ).2 ((h5 j).2.2.2 i).1, (pNeNatDegree φ).2 ((h5 j).2.2.2 i).2⟩⟩,
      (evalEqFderiv φ (fun _ => (map_zero φ).symm) (fun j => e1 (u j) τ (v j) m f) fun _ _ => (map_zero φ).symm).2 h6Impl,
      (evalEqFderiv φ (fun _ => rfl) (fun j => e2 (u j) τ (v j) m f (ξ j)) fun j => e3Impl (ξ j)).2 h7⟩

end SmoothHypersurfaces.EffectiveFormImpl
