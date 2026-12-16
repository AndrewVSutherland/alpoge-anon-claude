import P.ShafarevichVarieties.FlatIntegralModels.PerfectFieldVal

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.D.LieVanishingIdealCondition
open MvPolynomial
variable {N n d a b : ℕ} {K : Type} [Field K]

theorem hcmImpl {G : AddSubmonoidSubmoduleCarrier N K} (h : G.IsHomogeneous d) (n : ℕ) (q : AddSubmonoidSubmoduleCarrier N K) :
    homogeneousComponent (n + d) (q * G) = homogeneousComponent n q * G := by
  induction q using MvPolynomial.induction_on' with
  | monomial s a =>
    have m := isHomogeneous_monomial (d := s) a rfl
    rw [homogeneousComponent_of_mem (m.mul h), homogeneousComponent_of_mem m]
    simp only [add_left_inj, ite_mul, zero_mul]
  | add p q a b => rw [add_mul, map_add, map_add, a, b, add_mul]

theorem injectiveNotMemRange (h : n + 1 ≤ N) (κ : Fin (N - (n + 1)) → Fin N) : ∃ μ : Fin (n + 1) → Fin N, μ.Injective ∧ ∀ i, μ i ∉ Set.range κ := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin (n + 1) ↪ {i // ¬ i ∈ Set.range κ}) := Function.Embedding.nonempty_of_card_le (by
    have := Fintype.card_range_le κ
    rw [Fintype.card_subtype_compl]
    simp only [Fintype.card_fin] at this ⊢
    refine Nat.le_sub_of_add_le ((Nat.add_le_add_left (le_trans (le_of_eq ?_) this) _).trans (by omega))
    exact Fintype.card_congr (Equiv.refl _))
  exact ⟨fun i => e i, Subtype.val_injective.comp e.injective, fun i => (e i).2⟩

section
variable {O : ValuationSubring K} {I : Ideal (AddSubmonoidSubmoduleCarrier N K)} {P : Ideal (AddSubmonoidSubmoduleCarrier N O)} {E : ℕ} (p0 : P.IsPrime) (comapSubtype : I.comap (map O.subtype) ≤ P)
  (pm : ∀ c : O, O.valuation c < 1 → C c ∈ P) (addBound_2 : ∀ (f : AddSubmonoidSubmoduleCarrier N K) (m : ℕ), E ≤ m → f.IsHomogeneous m → f ∉ I →
    ∃ (c : K) (f₀ : AddSubmonoidSubmoduleCarrier N O), f₀.IsHomogeneous m ∧ f₀ ∉ P ∧ f - C c * map O.subtype f₀ ∈ I)
include p0 comapSubtype pm addBound_2

theorem equivEqZero (hI : ∀ f ∈ I, ∀ k, homogeneousComponent k f ∈ I) {t u : AddSubmonoidSubmoduleCarrier N O} {T M : ℕ} (ht : t.IsHomogeneous T)
    (hu : u.IsHomogeneous M) (hUNotMemP : u ∉ P) (h : map O.subtype t ∈ I ⊔ Ideal.span {map O.subtype u}) (l : Fin N) :
    ∃ v, X l ^ (E + M) * t - v * u ∈ I.comap (map O.subtype) := by
  obtain ⟨j, hSubmoduleMemSup_2, _, hw, s⟩ := Submodule.mem_sup.1 h
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 hw
  have k := hI _ (I.mul_mem_left (X l ^ (E + M)) hSubmoduleMemSup_2) (E + T + M)
  rw [eq_sub_of_add_eq s, mul_sub, ← mul_assoc, map_sub, hcmImpl (hu.map _),
    homogeneousComponent_of_mem ((isHomogeneous_X_pow l (E + M)).mul (ht.map _)), ite_eq_left (by omega)] at k
  have hvImpl := homogeneousComponent_isHomogeneous (E + T) (X l ^ (E + M) * w)
  generalize homogeneousComponent (E + T) (X l ^ (E + M) * w) = v at k hvImpl
  simp only [Ideal.mem_comap, map_sub, map_mul, map_pow, map_X]
  by_cases idealMvPolynomial_28 : v ∈ I
  · exact ⟨0, by simpa using I.add_mem k (I.mul_mem_right (map O.subtype u) idealMvPolynomial_28)⟩
  obtain ⟨c, v₀, -, v1, v2⟩ := addBound_2 v _ le_self_add hvImpl idealMvPolynomial_28
  have k := I.add_mem k (I.mul_mem_right (map O.subtype u) v2)
  rw [sub_mul, sub_add_sub_cancel] at k
  by_cases isAdicCompleteSpan : c ∈ O
  · exact ⟨C ⟨c, isAdicCompleteSpan⟩ * v₀, by rwa [map_mul, map_C]⟩
  have c1 : O.valuation c⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (lt_of_not_ge fun q => isAdicCompleteSpan ((O.valuation_le_one_iff c).1 q))
  have c2 : C c⁻¹ * C c = (1 : AddSubmonoidSubmoduleCarrier N K) := by rw [← C_mul, inv_mul_cancel₀ fun z : c = 0 => isAdicCompleteSpan (z ▸ O.zero_mem), C_1]
  lift c⁻¹ to O using (O.valuation_le_one_iff _).1 c1.le with c'
  have := P.sub_mem (P.mul_mem_right (X l ^ (E + M) * t) (pm c' c1)) (comapSubtype (show C c' * (X l ^ (E + M) * t) - v₀ * u ∈ _ by
    simp only [Ideal.mem_comap, map_sub, map_mul, map_pow, map_X, map_C, O.subtype_apply]
    convert I.mul_mem_left (C (c' : K)) k using 1
    linear_combination (map O.subtype v₀ * map O.subtype u) * c2))
  rw [sub_sub_cancel] at this
  exact ((p0.mem_or_mem this).elim v1 hUNotMemP).elim

theorem sMemEval (constantCoeffEqAdd : IdealInrBoundCondition) (gb : SubringGenCondition) (cr : MatrixMvPolynomialCondition_2) (ci : IsHomogeneousGenCondition_3) (cl : ValuationSubringIdealCondition_2) (m : IdealMvPolynomialCutMoveData n d a b I)
    (pr : I.IsPrime ∧ inrBound I = I ∧ ∀ l, X l ∉ I) (pXImpl : ∀ l, X l ∉ P) {q : ℕ} (G : Fin q → AddSubmonoidSubmoduleCarrier N O) (hG : ∀ j, (G j).IsHomogeneous d)
    (nN : n + 1 ≤ N) (monoMvPolynomial : inrBound (gen G) = I.comap (map O.subtype)) (rk : ComplexCarrier (N - (n + 1)) G)
    (traceEqZero : ∀ (k : Type) [Field k] (φ : O →+* k), SubringGenCondition_2 (N - (n + 1)) (toAffinePoint φ G))
    (zMod_10 : ∀ (k : Type) [Field k] (φ : O →+* k) e (γ : singleIdentityLeD N n a O) (ι : Fin (N - (n + 1)) → Fin q) κ μ l l' S S',
      map φ (rel e γ (G ∘ ι) κ μ l l' S S') = rel e (fun l S => map φ (γ l S)) (toAffinePoint φ G ∘ ι) κ μ l l' S S')
    (sp : ∀ (k : Type) [Field k] (φ : O →+* k) (x : Fin N → k), x ≠ 0 → ∃ (k' : Type) (_ : Field k') (φ' : O →+* k') (x' : Fin N → k'),
      x' ≠ 0 ∧ (subringInProof_3 (I.comap (map O.subtype)) φ' x' → subringInProof_3 P φ' x') ∧ ∀ (f : AddSubmonoidSubmoduleCarrier N O) (m : ℕ), f.IsHomogeneous m → eval₂ φ x f = 0 →
        eval₂ φ' x' f = 0) : ∃ e γ, IsHomogeneousEvalCondition n a b e (I.comap (map O.subtype)) γ := by
  classical
  have can := fun hI t u T M => equivEqZero p0 comapSubtype pm addBound_2 hI (t := t) (u := u) (T := T) (M := M)
  generalize hJImpl : I.comap (map O.subtype) = J at monoMvPolynomial sp comapSubtype can ⊢
  replace hJImpl := hJImpl.symm
  obtain ⟨idealValuationSubring, frameInProof_97, hMemOfPowMem⟩ := pr
  obtain ⟨e₀, γ₀, c1⟩ := m.canonical
  have iffIdealMemSpanSingleton : J.map (map O.subtype) = I := hJImpl ▸ (cl N K K O O (RingHom.id _) I fun _ => rfl).1
  have submoduleMatrix_6 : inrBound (gen (toAffinePoint O.subtype G)) = I := by
    rw [((gb N O _ G).2.2.2 K O.subtype).1]
    refine le_antisymm (((constantCoeffEqAdd N K _).2.2.1 I ((Ideal.map_mono ((constantCoeffEqAdd N O _).1.trans monoMvPolynomial.le)).trans iffIdealMemSpanSingleton.le)).trans frameInProof_97.le) ?_
    rw [← iffIdealMemSpanSingleton, ← monoMvPolynomial]
    exact ((constantCoeffEqAdd N O _).2.2.2.2.2.2 K O.subtype).1
  have pt := (ci N n a b e₀ K _ _ _ (traceEqZero K O.subtype) nN c1.1).1 (((constantCoeffEqAdd N K _).2.2.2.2.2.1 n a b e₀ _).1 (submoduleMatrix_6 ▸ c1))
  have r1 : ∀ (ι : Fin (N - (n + 1)) → Fin q) κ μ l l' S S', rel e₀ γ₀ (toAffinePoint O.subtype G ∘ ι) κ μ l l' S S' ∈ I := fun ι κ μ l l' S S' => by
    obtain ⟨r, h⟩ := (constantCoeffEqAdd N K (gen (toAffinePoint O.subtype G))).2.2.2.2.1 _ (fun k _ φ x o => (pt k φ x o).2 ι κ μ l l' S S') l
    exact (idealValuationSubring.mem_or_mem (idealValuationSubring.mem_of_pow_mem r (((constantCoeffEqAdd N K _).1.trans submoduleMatrix_6.le) h))).resolve_left (hMemOfPowMem l)
  have genIdentity : ∀ (k : Type) [Field k] (ψ : K →+* k) x, subringInProof_3 I ψ x → ∃ l S, x l ≠ 0 ∧ eval₂ ψ x (γ₀ l S) ≠ 0 := fun k _ ψ x hSubringEqSubtype => by
    obtain ⟨l', S, ne⟩ := (pt k ψ x (((constantCoeffEqAdd N K _).2.2.2.1 k ψ x).1.1 (submoduleMatrix_6 ▸ hSubringEqSubtype))).1
    obtain ⟨w, c, -, -, c0, v⟩ := c1.2 k ψ x hSubringEqSubtype.1 hSubringEqSubtype.2
    obtain ⟨l, xl⟩ := Function.ne_iff.1 hSubringEqSubtype.1
    rw [v] at ne
    exact ⟨l, S, xl, (v l S).trans_ne (mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ xl)) (right_ne_zero_of_mul ne))⟩
  have ex : (Finset.univ.filter fun p : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ₀ p.1 p.2 ∉ I).Nonempty := by_contra fun no => by
    obtain ⟨r, h⟩ := (constantCoeffEqAdd N K I).2.2.2.2.1 1 (fun k _ φ x o => by_contra fun _ => by
      obtain ⟨l, S, -, ne⟩ := genIdentity k φ x o
      exact no ⟨(l, S), Finset.mem_filter.2 ⟨Finset.mem_univ _, fun z => ne (o.2 _ z)⟩⟩) ⟨0, by omega⟩
    exact hMemOfPowMem _ (mul_one (X _ : AddSubmonoidSubmoduleCarrier N K) ▸ idealValuationSubring.mem_of_pow_mem r h)
  have memOfValuationLeOne_2 : ∀ l f, f ∉ I → X l ^ E * f ∉ I := fun l f h z => (idealValuationSubring.mem_or_mem z).elim (fun z => hMemOfPowMem l (idealValuationSubring.mem_of_pow_mem _ z)) h
  choose! c f₀ f1 f2 f3Impl using fun (p : Fin N × (Fin a → Fin (n + 1) → Fin N)) h =>
    addBound_2 _ _ le_self_add ((isHomogeneous_X_pow p.1 E).mul (c1.1 p.1 p.2)) (memOfValuationLeOne_2 p.1 _ h)
  obtain ⟨p₀, m₀, aevalEqZero⟩ := Finset.exists_max_image _ (fun p => O.valuation (c p)) ex
  replace m₀ := (Finset.mem_filter.1 m₀).2
  have c0 : c p₀ ≠ 0 := fun z => memOfValuationLeOne_2 p₀.1 _ m₀ (by simpa [z] using f3Impl p₀ m₀)
  have mk : ∀ l S, ∃ g : AddSubmonoidSubmoduleCarrier N O, g.IsHomogeneous (E + e₀ + a * (n + 1) + b) ∧ X l ^ E * γ₀ l S - C (c p₀) * map O.subtype g ∈ I ∧
      ((l, S) = p₀ → g ∉ P) := fun l S => by
    by_cases h : γ₀ l S ∈ I
    · exact ⟨0, isHomogeneous_zero _ _ _, by rw [map_zero, mul_zero, sub_zero]; exact I.mul_mem_left _ h, fun z => (m₀ (z ▸ h)).elim⟩
    obtain ⟨t, etaleLam⟩ := (O.valuation_le_iff _ _).1 (aevalEqZero (l, S) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    refine ⟨C t * f₀ (l, S), ?_, ?_, fun z k => ?_⟩
    · simpa only [add_assoc] using (f1 (l, S) h).C_mul t
    · rw [map_mul, map_C, ← mul_assoc, ← C_mul, mul_comm (c p₀), O.subtype_apply, etaleLam]
      exact f3Impl (l, S) h
    · rw [z] at etaleLam
      rw [show t = 1 from Subtype.ext ((mul_eq_right₀ c0).1 etaleLam), map_one, one_mul] at k
      exact f2 (l, S) h k
  choose γ q1Impl q2Impl q3Impl using mk
  have r2 : ∀ (ι : Fin (N - (n + 1)) → Fin q) κ μ l l' S S', rel (E + e₀) γ (G ∘ ι) κ μ l l' S S' ∈ J := fun ι κ μ l l' S S' => by
    rw [hJImpl, Ideal.mem_comap, zMod_10, ← I.unit_mul_mem_iff_mem (c0.isUnit.map C)]
    have := r1 ι κ μ l l' S S'
    unfold rel at this ⊢
    generalize ∏ t, (Matrix.of fun i j => detEqUpdate (toAffinePoint O.subtype G ∘ ι) κ (μ i) (X (S' t j))).det = D' at this ⊢
    generalize ∏ t, (Matrix.of fun i j => detEqUpdate (toAffinePoint O.subtype G ∘ ι) κ (μ i) (X (S t j))).det = D at this ⊢
    convert I.add_mem (I.sub_mem (I.mul_mem_left (X l ^ E * X l' ^ E) this) (I.mul_mem_left (X l' ^ (E + e₀) * D') (q2Impl l S)))
      (I.mul_mem_left (X l ^ (E + e₀) * D) (q2Impl l' S')) using 1
    ring
  have g2 : ∀ (k : Type) [Field k] (ψ : K →+* k) x, subringInProof_3 I ψ x → ∃ l S, eval₂ (ψ.comp O.subtype) x (γ l S) ≠ 0 := fun F _ ψ x o => by
    obtain ⟨l, S, xl, ne⟩ := genIdentity F ψ x o
    refine ⟨l, S, fun z => ?_⟩
    have := o.2 _ (q2Impl l S)
    rw [eval₂_sub, eval₂_mul, eval₂_mul, eval₂_map, z, mul_zero, sub_zero, eval₂_pow, eval₂_X] at this
    exact mul_ne_zero (pow_ne_zero _ xl) ne this
  have nz : ∀ (k : Type) [Field k] (φ : O →+* k) x, subringInProof_3 (gen G) φ x → ∃ l S, eval₂ φ x (γ l S) ≠ 0 := fun F _ φ' x' hSubGt_2 => by
    by_contra no
    obtain ⟨F, _, φ, x, x0, hSubGt_3, z⟩ := sp F φ' x' hSubGt_2.1
    replace hSubGt_2 := ((gb N O _ G).1 F φ x).1.2 ⟨x0, fun j => z _ _ (hG j) (hSubGt_2.2 _ (Ideal.subset_span ⟨j, rfl⟩))⟩
    have o : subringInProof_3 J φ x := monoMvPolynomial ▸ ((constantCoeffEqAdd N O _).2.2.2.1 F φ x).1.2 hSubGt_2
    replace hSubGt_3 := hSubGt_3 o
    obtain ⟨ι, κ, ne⟩ := rk F φ x hSubGt_2
    obtain ⟨μ, μ1, μ2⟩ := injectiveNotMemRange nN κ
    obtain ⟨l, xl⟩ := Function.ne_iff.1 o.1
    replace xl : x l ≠ 0 := xl
    have addBound : ∀ l' S', ∃ D, X l ^ (E + e₀) * (adjugateEqPerm G ι κ ^ (n + 1)) ^ a * γ l' S' - D * γ l (fun _ => μ) ∈ J := fun l' S' => ⟨_, by
      have := r2 ι κ μ l' l S' fun _ => μ
      have dg : (Matrix.of fun i j => detEqUpdate (G ∘ ι) κ (μ i) (X (μ j))) = Matrix.diagonal fun _ => adjugateEqPerm G ι κ := Matrix.ext fun i j => by
        rw [Matrix.of_apply, (cr N _ O _ κ _).2.2.1 _ (μ2 j), Matrix.diagonal_apply]
        exact if_congr (μ1.eq_iff.trans eq_comm) rfl rfl
      unfold rel at this
      rwa [Finset.prod_const, dg, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at this⟩
    have u0 : eval₂ φ x (γ l fun _ => μ) = 0 := z _ _ (q1Impl _ _) (by_contra fun c => no ⟨_, _, c⟩)
    have u1 := q1Impl l fun _ => μ
    generalize γ l (fun _ => μ) = u at addBound u0 u1
    have hu : u ∉ P := fun c => by
      obtain ⟨D, r⟩ := addBound p₀.1 p₀.2
      have := add_mem (comapSubtype r) (Ideal.mul_mem_left _ D c)
      rw [sub_add_cancel] at this
      exact (p0.mem_or_mem this).elim (fun c => (p0.mem_or_mem c).elim (fun c => pXImpl l (p0.mem_of_pow_mem _ c))
        fun c => ne (hSubGt_3.2 _ (p0.mem_of_pow_mem _ (p0.mem_of_pow_mem _ c)))) (q3Impl _ _ rfl)
    obtain ⟨r, hr⟩ := (constantCoeffEqAdd N K (I ⊔ Ideal.span {map O.subtype u})).2.2.2.2.1 (map O.subtype (X l * adjugateEqPerm G ι κ))
      (fun F' _ ψ y o' => by_contra fun c => by
        rw [eval₂_map, eval₂_mul, eval₂_X] at c
        obtain ⟨l', S', ne'⟩ := g2 F' ψ y ⟨o'.1, fun f h => o'.2 f (Ideal.mem_sup_left h)⟩
        obtain ⟨D, r⟩ := addBound l' S'
        have := o'.2 _ (Ideal.mem_sup_left (Ideal.mem_comap.1 (hJImpl.le r)))
        have primrecGtUnpair := o'.2 _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        rw [eval₂_map] at this primrecGtUnpair
        rw [eval₂_sub, eval₂_mul, eval₂_mul, eval₂_mul, primrecGtUnpair, mul_zero, sub_zero, eval₂_pow, eval₂_pow, eval₂_pow, eval₂_X] at this
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul c))
          (pow_ne_zero _ (pow_ne_zero _ (right_ne_zero_of_mul c)))) ne' this) l
    obtain ⟨v, t⟩ := can (submoduleMatrix_6 ▸ ((gb N K _ _).2.1 _ fun j => (hG j).map O.subtype).2.1) _ u _ _
      (((isHomogeneous_X _ l).mul ((isHomogeneous_X _ l).mul ((gb N O _ G).2.2.1 d _ hG ι κ))).pow r) u1 hu
      (by rwa [map_pow, map_mul, map_X]) l
    have := o.2 _ t
    rw [eval₂_sub, eval₂_mul, eval₂_mul, u0, mul_zero, sub_zero, eval₂_pow, eval₂_pow, eval₂_mul, eval₂_mul, eval₂_X] at this
    exact mul_ne_zero (pow_ne_zero _ xl) (pow_ne_zero _ (mul_ne_zero xl (mul_ne_zero xl ne))) this
  refine ⟨E + e₀, γ, monoMvPolynomial ▸ ((constantCoeffEqAdd N O _).2.2.2.2.2.1 n a b _ γ).2 ⟨q1Impl, fun k _ φ x x0 h => ?_⟩⟩
  have b1Impl := ((constantCoeffEqAdd N O (gen G)).2.2.2.2.2.2 k φ).2.1
  rw [← ((gb N O _ G).2.2.2 k φ).1] at b1Impl
  obtain ⟨w, s, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20⟩ := ((ci N n a b _ k _ _ _ (traceEqZero k φ) nN fun l S => (q1Impl l S).map φ).2 fun F _ ψ y o => by
    have o := (b1Impl F ψ y).1.1 o
    simp only [← zMod_10, eval₂_map]
    exact ⟨nz F _ y o, fun ι κ μ l l' S S' => (((constantCoeffEqAdd N O _).2.2.2.1 F _ y).1.2 o).2 _ (monoMvPolynomial.ge (r2 ι κ μ l l' S S'))⟩).2 k (RingHom.id k) x x0
      ((b1Impl k (RingHom.id k) x).1.2 ⟨x0, h⟩).2
  exact ⟨w, s, w1Impl, w2Impl.trans ((b1Impl k (RingHom.id k) x).2 ⟨x0, h⟩), submoduleExpSym, fun l S => (eval₂_map φ x (RingHom.id k) _).symm.trans (submoduleInProof_20 l S)⟩
end

end ProjectiveVarieties.D.LieVanishingIdealCondition
