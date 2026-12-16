import P.ShafarevichVarieties.JacobianCriterion.EtaleCoordinates3

noncomputable section

open MvPolynomial
open scoped Matrix

namespace ProjectiveVarieties

namespace BallSigCondition

variable {N : ℕ} {A : Type} [CommRing A]

def sig (M : Matrix (Fin N) (Fin N) A) : AddSubmonoidSubmoduleCarrier N A →+* AddSubmonoidSubmoduleCarrier N A :=
  (aeval (fun i => ∑ j, C (M i j) * X j) : AddSubmonoidSubmoduleCarrier N A →ₐ[A] AddSubmonoidSubmoduleCarrier N A).toRingHom

lemma sigEqSmoothHypersurfaces (M : Matrix (Fin N) (Fin N) A) (F : AddSubmonoidSubmoduleCarrier N A) : sig M F = SmoothHypersurfaces.subst M F := rfl

lemma sigIdentity_9 (M : Matrix (Fin N) (Fin N) A) (a : A) : sig M (C a) = C a := by
  rw [sigEqSmoothHypersurfaces, SmoothHypersurfaces.subst, aeval_C]
  rfl

lemma smoothHypersurfacesEqSum (M : Matrix (Fin N) (Fin N) A) (l : Fin N) :
    SmoothHypersurfaces.subst M (X l : AddSubmonoidSubmoduleCarrier N A) = ∑ j, C (M l j) * X j := by
  simp [SmoothHypersurfaces.subst]

lemma moveEqSig (g : GL (Fin N) A) (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) : move g I = I.map (sig g.val) := rfl

lemma comp (constantCoeffEqAdd : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3) (M M' : Matrix (Fin N) (Fin N) A) (F : AddSubmonoidSubmoduleCarrier N A) :
    SmoothHypersurfaces.subst M' (SmoothHypersurfaces.subst M F) = SmoothHypersurfaces.subst (M * M') F := (constantCoeffEqAdd N A F).2.1 M M'

lemma smoothHypersurfacesEqF_2 (constantCoeffEqAdd : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3) (g : GL (Fin N) A) (F : AddSubmonoidSubmoduleCarrier N A) :
    SmoothHypersurfaces.subst g⁻¹.val (SmoothHypersurfaces.subst g.val F) = F := by
  rw [comp constantCoeffEqAdd, Units.mul_inv, (constantCoeffEqAdd N A F).1]

lemma smoothHypersurfacesEqF (constantCoeffEqAdd : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3) (g : GL (Fin N) A) (F : AddSubmonoidSubmoduleCarrier N A) :
    SmoothHypersurfaces.subst g.val (SmoothHypersurfaces.subst g⁻¹.val F) = F := by
  rw [comp constantCoeffEqAdd, Units.inv_mul, (constantCoeffEqAdd N A F).1]

lemma moveIffSmoothHypersurfaces (constantCoeffEqAdd : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3) (g : GL (Fin N) A) (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) (f : AddSubmonoidSubmoduleCarrier N A) :
    f ∈ move g I ↔ SmoothHypersurfaces.subst g⁻¹.val f ∈ I := by
  rw [moveEqSig]
  constructor
  · intro hf
    have hle : I.map (sig g.val) ≤ I.comap (sig g⁻¹.val) := by
      rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, Ideal.mem_comap, sigEqSmoothHypersurfaces, sigEqSmoothHypersurfaces, smoothHypersurfacesEqF_2 constantCoeffEqAdd]
      exact hp
    have h2 := hle hf
    rwa [Ideal.mem_comap, sigEqSmoothHypersurfaces] at h2
  · intro hf
    have h2 := Ideal.mem_map_of_mem (sig g.val) hf
    rwa [sigEqSmoothHypersurfaces, smoothHypersurfacesEqF constantCoeffEqAdd] at h2

lemma smoothHypersurfacesIff (constantCoeffEqAdd : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3) (g : GL (Fin N) A) (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) (f : AddSubmonoidSubmoduleCarrier N A) :
    SmoothHypersurfaces.subst g.val f ∈ move g I ↔ f ∈ I := by
  rw [moveIffSmoothHypersurfaces constantCoeffEqAdd, smoothHypersurfacesEqF_2 constantCoeffEqAdd]

lemma tagIdentity_3 (constantCoeffEqAdd : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3) (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) : move 1 I = I := by
  ext f
  rw [moveIffSmoothHypersurfaces constantCoeffEqAdd, inv_one, Units.val_one, (constantCoeffEqAdd N A f).1]

lemma moveIdentity_41 (constantCoeffEqAdd : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3) (g h : GL (Fin N) A) (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) :
    move h (move g I) = move (g * h) I := by
  ext f
  rw [moveIffSmoothHypersurfaces constantCoeffEqAdd, moveIffSmoothHypersurfaces constantCoeffEqAdd, moveIffSmoothHypersurfaces constantCoeffEqAdd, comp constantCoeffEqAdd, mul_inv_rev, Units.val_mul]

def scalarColumnImage {R : Type} [CommRing R] (I : Ideal R) (F : R) : Ideal R where
  carrier := {p | p * F ∈ I}
  add_mem' := fun {a b} ha hb => by
    show (a + b) * F ∈ I
    rw [add_mul]
    exact I.add_mem ha hb
  zero_mem' := by
    show (0 : R) * F ∈ I
    rw [zero_mul]
    exact I.zero_mem
  smul_mem' := fun c p hp => by
    show c • p * F ∈ I
    rw [smul_eq_mul, mul_assoc]
    exact I.mul_mem_left c hp

lemma idealMembership {R ι : Type} [CommRing R] [Fintype ι] (I : Ideal R) (F : R) (y a : ι → R)
    (hy : ∀ j, ∃ e : ℕ, y j ^ e * F ∈ I) : ∃ e : ℕ, (∑ j, a j * y j) ^ e * F ∈ I := by
  have hr : (∑ j, a j * y j) ∈ (scalarColumnImage I F).radical := by
    refine sum_mem fun j _ => Ideal.mul_mem_left _ _ ?_
    obtain ⟨e, he⟩ := hy j
    exact Ideal.mem_radical_of_pow_mem (Ideal.le_radical (show y j ^ e ∈ scalarColumnImage I F from he))
  obtain ⟨e, he⟩ : ∃ e : ℕ, (∑ j, a j * y j) ^ e ∈ scalarColumnImage I F := hr
  exact ⟨e, he⟩

lemma smoothHypersurfacesIdentity (constantCoeffEqAdd : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3) (g : GL (Fin N) A) (l : Fin N) :
    (X l : AddSubmonoidSubmoduleCarrier N A) = ∑ j, C (g.val l j) * SmoothHypersurfaces.subst g⁻¹.val (X j) := by
  calc (X l : AddSubmonoidSubmoduleCarrier N A) = SmoothHypersurfaces.subst g⁻¹.val (SmoothHypersurfaces.subst g.val (X l)) := (smoothHypersurfacesEqF_2 constantCoeffEqAdd g _).symm
    _ = _ := by
      rw [smoothHypersurfacesEqSum]
      simp only [← sigEqSmoothHypersurfaces, map_sum, map_mul, sigIdentity_9]

lemma inrBoundEqMove (constantCoeffEqAdd : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3) (g : GL (Fin N) A) (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) :
    inrBound (move g I) = move g (inrBound I) := by
  ext f
  rw [moveIffSmoothHypersurfaces constantCoeffEqAdd g (inrBound I)]
  have key : ∀ (l : Fin N) (e : ℕ), X l ^ e * f ∈ move g I ↔
      SmoothHypersurfaces.subst g⁻¹.val (X l) ^ e * SmoothHypersurfaces.subst g⁻¹.val f ∈ I := by
    intro l e
    simp only [moveIffSmoothHypersurfaces constantCoeffEqAdd, ← sigEqSmoothHypersurfaces, map_mul, map_pow]
  show (∀ l, ∃ e : ℕ, X l ^ e * f ∈ move g I) ↔ ∀ l, ∃ e : ℕ, X l ^ e * SmoothHypersurfaces.subst g⁻¹.val f ∈ I
  simp only [key]
  constructor
  · intro h l
    rw [smoothHypersurfacesIdentity constantCoeffEqAdd g l]
    exact idealMembership I _ (fun j => SmoothHypersurfaces.subst g⁻¹.val (X j)) (fun j => C (g.val l j)) h
  · intro h l
    rw [smoothHypersurfacesEqSum]
    exact idealMembership I _ X (fun j => C (g⁻¹.val l j)) h

lemma genEqMove (g : GL (Fin N) A) {J : Type} (G : J → AddSubmonoidSubmoduleCarrier N A) :
    gen (fun j => SmoothHypersurfaces.subst g.val (G j)) = move g (gen G) := by
  unfold gen
  rw [moveEqSig, Ideal.map_span, ← Set.range_comp]
  try rfl

lemma moveIdentity_25 (constantCoeffEqAdd : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3) (g : GL (Fin N) A) (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) {B : Type} [CommRing B]
    (ψ : A →+* B) : (move g I).map (map ψ) = move (Matrix.GeneralLinearGroup.map ψ g) (I.map (map ψ)) := by
  rw [moveEqSig, moveEqSig, Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext fun F => ((constantCoeffEqAdd N A F).2.2.2.2.2.1 B ψ).1 g.val

lemma mvPolynomialIdentity_31 {k : Type} [CommRing k] (φ : A →+* k) (M : Matrix (Fin N) (Fin N) A) (x : Fin N → k)
    (F : AddSubmonoidSubmoduleCarrier N A) : eval₂ φ x (SmoothHypersurfaces.subst M F) = eval₂ φ ((M.map φ) *ᵥ x) F := by
  have h : (eval₂Hom φ x).comp (sig M) = eval₂Hom φ ((M.map φ) *ᵥ x) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [sigIdentity_9]
    · simp [sigEqSmoothHypersurfaces, smoothHypersurfacesEqSum, Matrix.mulVec, dotProduct]
  exact congrArg (fun r : AddSubmonoidSubmoduleCarrier N A →+* k => r F) h

lemma mulVecDistinct {k : Type} [CommRing k] (u : GL (Fin N) k) (x : Fin N → k) :
    u.val *ᵥ x ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro h hx
    exact h (by rw [hx, Matrix.mulVec_zero])
  · intro h hx
    apply h
    have : u⁻¹.val *ᵥ (u.val *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [← this, hx, Matrix.mulVec_zero]

lemma subringIff_13 (constantCoeffEqAdd : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3) (g : GL (Fin N) A) (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) {k : Type} [Field k]
    (φ : A →+* k) (x : Fin N → k) : subringInProof_3 (move g I) φ x ↔ subringInProof_3 I φ ((g.val.map φ) *ᵥ x) := by
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin N) k, u.val = g.val.map φ :=
    ⟨Matrix.GeneralLinearGroup.map φ g, rfl⟩
  unfold subringInProof_3
  rw [← hu, mulVecDistinct]
  refine and_congr Iff.rfl ⟨fun h f hf => ?_, fun h f hf => ?_⟩
  · have := h _ ((smoothHypersurfacesIff constantCoeffEqAdd g I f).2 hf)
    rwa [mvPolynomialIdentity_31, ← hu] at this
  · rw [← smoothHypersurfacesEqF constantCoeffEqAdd g f, mvPolynomialIdentity_31, ← hu]
    exact h _ ((moveIffSmoothHypersurfaces constantCoeffEqAdd g I f).1 hf)

lemma differentialEqAevalAeval (constantCoeffEqAdd : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3) {k : Type} [Field k] (φ : A →+* k) (M : Matrix (Fin N) (Fin N) A)
    (x w : Fin N → k) (F : AddSubmonoidSubmoduleCarrier N A) : ∑ i, eval₂ φ x (pderiv i (SmoothHypersurfaces.subst M F)) * w i =
      ∑ i, eval₂ φ ((M.map φ) *ᵥ x) (pderiv i F) * ((M.map φ) *ᵥ w) i := by
  have h1 : ∀ j, eval₂ φ x (pderiv j (SmoothHypersurfaces.subst M F)) =
      ∑ i, M.map φ i j * eval₂ φ ((M.map φ) *ᵥ x) (pderiv i F) := by
    intro j
    have := (constantCoeffEqAdd N k (map φ F)).2.2.2.2.2.2.2.1 (M.map φ) x j
    rw [← ((constantCoeffEqAdd N A F).2.2.2.2.2.1 k φ).1 M] at this
    simpa only [pderiv_map, eval_map] using this
  simp only [h1, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma tangentIff_2 (constantCoeffEqAdd : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3) (g : GL (Fin N) A) (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) {k : Type} [Field k]
    (φ : A →+* k) (x w : Fin N → k) : w ∈ tangent (move g I) φ x ↔
      (g.val.map φ) *ᵥ w ∈ tangent I φ ((g.val.map φ) *ᵥ x) := by
  simp only [tangent, Set.mem_ofPred_eq]
  constructor
  · intro h f hf
    have := h _ ((smoothHypersurfacesIff constantCoeffEqAdd g I f).2 hf)
    rwa [differentialEqAevalAeval constantCoeffEqAdd] at this
  · intro h f hf
    rw [← smoothHypersurfacesEqF constantCoeffEqAdd g f, differentialEqAevalAeval constantCoeffEqAdd]
    exact h _ ((moveIffSmoothHypersurfaces constantCoeffEqAdd g I f).1 hf)

lemma moveInProof_9 (constantCoeffEqAdd : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3) (g : GL (Fin N) A) (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) (hI : IndexMatrixCondition I) :
    IndexMatrixCondition (move g I) := by
  intro k _ _ φ l hl
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin N) k, u.val = g.val.map φ :=
    ⟨Matrix.GeneralLinearGroup.map φ g, rfl⟩
  have h2 : l ᵥ* u⁻¹.val = 0 := by
    refine hI k φ _ fun y hy => ?_
    have hx : subringInProof_3 (move g I) φ (u⁻¹.val *ᵥ y) := by
      rw [subringIff_13 constantCoeffEqAdd, ← hu, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      exact hy
    have h3 := hl _ hx
    change l ⬝ᵥ (u⁻¹.val *ᵥ y) = 0 at h3
    change (l ᵥ* u⁻¹.val) ⬝ᵥ y = 0
    rwa [Matrix.dotProduct_mulVec] at h3
  calc l = (l ᵥ* u⁻¹.val) ᵥ* u.val := by
        rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
    _ = 0 := by rw [h2, Matrix.zero_vecMul]

lemma homogeneousComponentEqRename (c q : AddSubmonoidSubmoduleCarrier N A) (e D : ℕ) (hq : q.IsHomogeneous e) :
    homogeneousComponent (D + e) (c * q) = homogeneousComponent D c * q := by
  have step : ∀ i, homogeneousComponent (D + e) (homogeneousComponent i c * q) =
      if D = i then homogeneousComponent i c * q else 0 := by
    intro i
    rw [homogeneousComponent_of_mem (m := D + e) (n := i + e) (p := homogeneousComponent i c * q)
      ((homogeneousComponent_isHomogeneous i c).mul hq)]
    by_cases h : D = i
    · simp [h]
    · simp [h]
  conv_lhs => rw [← sum_homogeneousComponent (φ := c), Finset.sum_mul, map_sum]
  simp only [step, Finset.sum_ite_eq, Finset.mem_range]
  by_cases h : D < c.totalDegree + 1
  · rw [if_pos h]
  · rw [if_neg h, homogeneousComponent_eq_zero (n := D) (φ := c) (by omega), zero_mul]

lemma moveInProof_7 (constantCoeffEqAdd : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3) (g : GL (Fin N) A) (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) (hs : inrBound I = I)
    (hI : MvPolynomialIsHomogeneousCondition_13 I) : MvPolynomialIsHomogeneousCondition_13 (move g I) := by
  intro e gg hgg hcomp
  obtain ⟨y, hy⟩ : ∃ y : Fin N → AddSubmonoidSubmoduleCarrier N A, ∀ l, y l = SmoothHypersurfaces.subst g⁻¹.val (X l) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin N → AddSubmonoidSubmoduleCarrier N A, ∀ l, h l = SmoothHypersurfaces.subst g⁻¹.val (gg l) := ⟨_, fun _ => rfl⟩
  have hyh : ∀ l, (y l ^ e).IsHomogeneous e := fun l => by
    have := ((constantCoeffEqAdd N A (X l)).2.2.1 g⁻¹.val 1 (isHomogeneous_X (R := A) l)).pow e
    rw [hy l]
    simpa only [one_mul] using this
  have permInProof_12 : ∀ l, (h l).IsHomogeneous (e + 1) := fun l => by
    rw [hh l]
    exact (constantCoeffEqAdd N A (gg l)).2.2.1 g⁻¹.val (e + 1) (hgg l)
  have isCoprimeInProof_29 : ∀ m, (X m : AddSubmonoidSubmoduleCarrier N A) = ∑ l, C (g.val m l) * y l := fun m => by
    simp only [hy]
    exact smoothHypersurfacesIdentity constantCoeffEqAdd g m
  have hc2Impl : ∀ l l', y l' ^ e * h l - y l ^ e * h l' ∈ I := fun l l' => by
    have := (moveIffSmoothHypersurfaces constantCoeffEqAdd g I _).1 (hcomp l l')
    simp only [hy, hh]
    simpa only [← sigEqSmoothHypersurfaces, map_sub, map_mul, map_pow] using this
  have hK : ∀ m, ∃ subalgebraInProof_4 : ℕ, (X m : AddSubmonoidSubmoduleCarrier N A) ^ subalgebraInProof_4 ∈ Ideal.span (Set.range fun l => y l ^ e) := fun m => by
    obtain ⟨subalgebraInProof_4, h0⟩ := idealMembership (Ideal.span (Set.range fun l => y l ^ e)) 1 y (fun l => C (g.val m l))
      (fun j => ⟨e, by rw [mul_one]; exact Ideal.subset_span ⟨j, rfl⟩⟩)
    exact ⟨subalgebraInProof_4, by rw [isCoprimeInProof_29 m]; simpa only [mul_one] using h0⟩
  choose subalgebraInProof_4 hE0 using hK
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = e + ∑ m, subalgebraInProof_4 m := ⟨_, rfl⟩
  have heE : e ≤ E := by omega
  have hBoundedDegreeMemUniv : ∀ m, (X m : AddSubmonoidSubmoduleCarrier N A) ^ E ∈ Ideal.span (Set.range fun l => y l ^ e) := fun m => by
    have h1 : subalgebraInProof_4 m ≤ E := by
      rw [hE]
      exact Nat.le_trans (Finset.single_le_sum (fun i _ => Nat.zero_le (subalgebraInProof_4 i)) (Finset.mem_univ m))
        (Nat.le_add_left _ _)
    rw [← Nat.sub_add_cancel h1, pow_add]
    exact Ideal.mul_mem_left _ _ (hE0 m)
  choose c hc using fun m => (Submodule.mem_span_range_iff_exists_fun (R := AddSubmonoidSubmoduleCarrier N A)).1 (hBoundedDegreeMemUniv m)
  obtain ⟨c', hAlgebraMapEqSubmodule⟩ : ∃ c' : Fin N → Fin N → AddSubmonoidSubmoduleCarrier N A,
      ∀ m l, c' m l = homogeneousComponent (E - e) (c m l) := ⟨_, fun _ _ => rfl⟩
  have hc' : ∀ m, (X m : AddSubmonoidSubmoduleCarrier N A) ^ E = ∑ l, c' m l * y l ^ e := fun m => by
    have h1 := congrArg (fun p => homogeneousComponent E p) (hc m)
    try dsimp only at h1
    rw [homogeneousComponent_eq_self (isHomogeneous_X_pow (R := A) m E), map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    have key := homogeneousComponentEqRename (c m l) (y l ^ e) e (E - e) (hyh l)
    rw [Nat.sub_add_cancel heE] at key
    rw [smul_eq_mul, key, hAlgebraMapEqSubmodule]
  obtain ⟨G', hG'⟩ : ∃ G' : Fin N → AddSubmonoidSubmoduleCarrier N A, ∀ m, G' m = ∑ l, c' m l * h l := ⟨_, fun _ => rfl⟩
  have hG : ∀ m, (G' m).IsHomogeneous (E + 1) := fun m => by
    have := IsHomogeneous.sum Finset.univ (fun l => c' m l * h l) (E - e + (e + 1))
      (fun l _ => by rw [hAlgebraMapEqSubmodule]; exact (homogeneousComponent_isHomogeneous _ _).mul (permInProof_12 l))
    rw [hG' m]
    rwa [show E - e + (e + 1) = E + 1 by omega] at this
  have hU : ∀ m l, ∑ l', c' m l' * (y l' ^ e * h l - y l ^ e * h l') =
      X m ^ E * h l - y l ^ e * G' m := by
    intro m l
    rw [hc' m, hG' m, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hUI : ∀ m l, X m ^ E * h l - y l ^ e * G' m ∈ I := fun m l => by
    rw [← hU m l]
    exact sum_mem fun l' _ => I.mul_mem_left _ (hc2Impl l l')
  have compat : ∀ m m', X m' ^ E * G' m - X m ^ E * G' m' ∈ I := fun m m' => by
    have eq : X m' ^ E * G' m - X m ^ E * G' m' =
        ∑ l, c' m l * (X m' ^ E * h l - y l ^ e * G' m') := by
      rw [hc' m, hG' m, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [eq]
    exact sum_mem fun l _ => I.mul_mem_left _ (hUI m' l)
  obtain ⟨pairIdentity, rEqZero, hPairIdentityCompat⟩ := hI E G' hG compat
  have hl : ∀ l, h l - y l ^ e * pairIdentity ∈ I := fun l => by
    rw [← hs]
    show ∀ m, ∃ u : ℕ, X m ^ u * (h l - y l ^ e * pairIdentity) ∈ I
    intro m
    refine ⟨E, ?_⟩
    have eq : X m ^ E * (h l - y l ^ e * pairIdentity) =
        (X m ^ E * h l - y l ^ e * G' m) + y l ^ e * (G' m - X m ^ E * pairIdentity) := by ring
    rw [eq]
    exact I.add_mem (hUI m l) (I.mul_mem_left _ (hPairIdentityCompat m))
  refine ⟨SmoothHypersurfaces.subst g.val pairIdentity, (constantCoeffEqAdd N A pairIdentity).2.2.1 g.val 1 rEqZero, fun l => ?_⟩
  have e1 : SmoothHypersurfaces.subst g⁻¹.val (gg l - X l ^ e * SmoothHypersurfaces.subst g.val pairIdentity) = h l - y l ^ e * pairIdentity := by
    rw [hh l, hy l]
    conv_rhs => rw [← smoothHypersurfacesEqF_2 constantCoeffEqAdd g pairIdentity]
    simp only [← sigEqSmoothHypersurfaces, map_sub, map_mul, map_pow]
  rw [moveIffSmoothHypersurfaces constantCoeffEqAdd, e1]
  exact hl l

end BallSigCondition

theorem smoothHypersurfaces_35 : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3 → IdealMoveCondition := by
  intro constantCoeffEqAdd
  unfold IdealMoveCondition
  intro N A _ I g
  exact ⟨BallSigCondition.tagIdentity_3 constantCoeffEqAdd I, fun f => BallSigCondition.smoothHypersurfacesIff constantCoeffEqAdd g I f, fun h => BallSigCondition.moveIdentity_41 constantCoeffEqAdd g h I,
    BallSigCondition.inrBoundEqMove constantCoeffEqAdd g I, fun J G => BallSigCondition.genEqMove g G, fun B _ ψ => BallSigCondition.moveIdentity_25 constantCoeffEqAdd g I ψ,
    fun k _ φ x => ⟨BallSigCondition.subringIff_13 constantCoeffEqAdd g I φ x, fun w => BallSigCondition.tangentIff_2 constantCoeffEqAdd g I φ x w⟩,
    BallSigCondition.moveInProof_9 constantCoeffEqAdd g I, fun hs hI => BallSigCondition.moveInProof_7 constantCoeffEqAdd g I hs hI⟩

end ProjectiveVarieties
