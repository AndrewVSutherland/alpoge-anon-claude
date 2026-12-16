import P.PadicFrobeniusMethod.FrobeniusEigenvalues.Subalgebra
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R]
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
variable {g g' s s' : FlipCondition n R} {w w' : diagonalFMembershipDiagonal l}

theorem mapMatrixIdentity_14 {R' : Type} [CommRing R'] (φ : R →+* R') (g : FlipCondition n R) (i) : φ.mapMatrix (g * ad H.L R (Pi.single i 1) - ad H.L R (g *ᵥ Pi.single i 1) * g) =
    φ.mapMatrix g * ad H.L R' (Pi.single i 1) - ad H.L R' (φ.mapMatrix g *ᵥ Pi.single i 1) * φ.mapMatrix g := by
  rw [map_sub, map_mul, map_mul, derivativeEqCoeff, derivativeEqCoeff]
  congr 2 <;> ext <;> simp [ad, Matrix.sum_apply]
theorem mapMatrixInProof_6 {R' : Type} [CommRing R'] (φ : R →+* R') (h : MvPolynomialIsHomogeneousCondition H.L g) : MvPolynomialIsHomogeneousCondition H.L (φ.mapMatrix g) :=
  aevalInProof_4 fun i => sub_eq_zero.1 (by rw [← mapMatrixIdentity_14, h, sub_self, map_zero])
theorem mapMatrixInProof_4 {R' : Type} [CommRing R'] (φ : R →+* R') (h : ProjectiveVarietiesCondition H w g) : ProjectiveVarietiesCondition H w (φ.mapMatrix g) := fun a b f => by simp [h a b f]
variable (H) in
structure SubMatrixRelEqCases (w : diagonalFMembershipDiagonal l) (g g' : FlipCondition n R) : Prop where
  inv : g * g' = 1
  hm : MvPolynomialIsHomogeneousCondition H.L g
  mon : ProjectiveVarietiesCondition H w g
  idealEqLog : ∀ a b k, H.wt b = Pi.single k 1 → H.wt a = w (H.wt b) → g a b = 1
theorem SubMatrixRelEqCases.map {R' : Type} [CommRing R'] (φ : R →+* R') (h : SubMatrixRelEqCases H w g g') : SubMatrixRelEqCases H w (φ.mapMatrix g) (φ.mapMatrix g') :=
  ⟨by rw [← map_mul, h.inv, map_one], mapMatrixInProof_6 φ h.hm, mapMatrixInProof_4 φ h.mon, fun a b k p q => by simp [h.idealEqLog a b k p q]⟩
theorem SubMatrixRelEqCases.comapSubmodule {ι : Type} {A : ι → Type} [∀ i, CommRing (A i)] (φ : ∀ i, R →+* A i) (inj : ∀ a, (∀ i, φ i a = 0) → a = 0)
    (h : ∀ i, SubMatrixRelEqCases H w ((φ i).mapMatrix g) ((φ i).mapMatrix g')) : SubMatrixRelEqCases H w g g' :=
  have k : ∀ {M N : FlipCondition n R}, (∀ i, (φ i).mapMatrix (M - N) = 0) → M = N := fun e =>
    sub_eq_zero.1 (Matrix.ext fun a b => inj _ fun i => congrFun₂ (e i) a b)
  ⟨k fun i => by rw [map_sub, map_mul, (h i).inv, map_one, sub_self], aevalInProof_4 fun j => k fun i => by rw [mapMatrixIdentity_14, (h i).hm, sub_self],
    fun a b f => inj _ fun i => (h i).mon a b f, fun a b k p q => sub_eq_zero.1 (inj _ fun i => by
      rw [map_sub, map_one, sub_eq_zero]; exact (h i).idealEqLog a b k p q)⟩
theorem SubMatrixRelEqCases.toPIdentity (δ : StdIsUnitSepKaData H R) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b)) (h : SubMatrixRelEqCases H w g g') (h' : SubMatrixRelEqCases H w s s') : g = s ∧ g' = s' := by
  obtain ⟨u, -, e⟩ := Decompositions.coeffIff.1 (δ.tor (A := ⊤) ((h.hm.fderivIdentity h.inv).mul h'.hm) (Decompositions.mulEqOne_6 (mul_eq_one_comm.1 h.inv) h'.inv)
    (h'.mon.mvPolynomialPolynomial_2 (h.mon.fderivIdentity h.inv)) fun _ => trivial)
  replace e : s = g * Decompositions.logBound_4 H u := by rw [← e, ← mul_assoc, h.inv, one_mul]
  obtain rfl : u = 1 := funext fun k => Units.ext (by
    obtain ⟨b, hb⟩ := δ.hasFDerivAtIdentity.base.1 k
    obtain ⟨a, ha⟩ := hw b
    have := h'.idealEqLog a b k hb ha
    rwa [e, Decompositions.logBound_4, mul_diagonal, h.idealEqLog a b k hb ha, one_mul, hb, Decompositions.singleIdentity_13] at this)
  rw [Decompositions.oneIdentity_18, mul_one] at e
  exact ⟨e.symm, right_inv_eq_right_inv h.inv (e ▸ h'.inv)⟩
variable (H) in
def SubmoduleCenCondition (w : diagonalFMembershipDiagonal l) : Prop := (∀ b, ∃ a, H.wt a = w (H.wt b)) ∧ (∀ b, ∃ a, H.wt a = w.symm (H.wt b)) ∧ ∀ v, w v ⬝ᵥ 1 = v ⬝ᵥ 1
theorem Std.ofInjOnRange (σ : Std H) : {w | SubmoduleCenCondition H w}.Finite :=
  Set.Finite.of_injOn (f := fun (w : diagonalFMembershipDiagonal l) b => w (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt}) (fun _ h => h.1)
    (fun _ _ _ _ e => σ.wIdentity_14 (congrFun e)) (Set.Finite.pi' fun _ => Set.finite_range _)
theorem Std.singleEqDiagonal (σ : Std H) (h1 : ∀ b, ∃ a, H.wt a = w (H.wt b)) (h2 : ∀ b, ∃ a, H.wt a = w.symm (H.wt b))
    (h : ∀ v, ElimInrCondition_2 H 1 ⊤ v → 0 ≤ w v ⬝ᵥ 1) : SubmoduleCenCondition H w := by
  have r := Decompositions.baseElim (Λ := ⊤) σ
  have p : ∀ k, ElimInrCondition_2 H 1 ⊤ (Pi.single k 1) := fun k => ⟨σ.base.1 k, trivial, by simp⟩
  have q : ∀ {w : diagonalFMembershipDiagonal l}, (∀ v, ElimInrCondition_2 H 1 ⊤ v → ElimInrCondition_2 H 1 ⊤ (w v)) → ∀ v, ElimInrCondition_2 H 1 ⊤ v → v ⬝ᵥ 1 ≤ w v ⬝ᵥ 1 := fun {w} h v a => by
    obtain ⟨b, rfl⟩ := a.1
    have z := (σ.base.2 b).resolve_right fun c => a.2.2.not_ge (Finset.sum_nonpos fun k _ => by simpa using c k)
    conv_rhs => rw [pi_eq_sum_univ' (H.wt b), map_sum, sum_dotProduct]
    exact Finset.sum_le_sum fun k _ => by
      rw [map_zsmul, smul_dotProduct]; exact mul_le_mul_of_nonneg_left (h _ (p k)).2.2 (z k)
  have a1 : ∀ v, ElimInrCondition_2 H 1 ⊤ v → ElimInrCondition_2 H 1 ⊤ (w v) := fun v a => by
    obtain ⟨b, rfl⟩ := a.1
    exact (σ.triImpl r (h1 b) trivial ((map_ne_zero_iff w w.injective).2 a.evalIffFilter)).resolve_right fun c => (h _ a).not_gt (by simpa using c.2.2)
  have a2 : ∀ v, ElimInrCondition_2 H 1 ⊤ v → ElimInrCondition_2 H 1 ⊤ (w.symm v) := fun v a => by
    obtain ⟨b, rfl⟩ := a.1
    exact (σ.triImpl r (h2 b) trivial ((map_ne_zero_iff _ w.symm.injective).2 a.evalIffFilter)).resolve_right fun c => a.negDotProduct (by simpa using a1 _ c)
  refine ⟨h1, h2, fun v => ?_⟩
  rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by
    rw [map_zsmul, smul_dotProduct, smul_dotProduct, le_antisymm (q a1 _ (p k)) (by simpa using q a2 _ (a1 _ (p k)))]
theorem existsSubmoduleMatrixImp [Nontrivial R] (h : ProjectiveVarietiesCondition H w g) (e : g * g' = 1) (b) : ∃ a, H.wt a = w (H.wt b) :=
  (Decompositions.valueNeZero_27 e b).imp fun a f => not_not.1 (mt (h a b) f)
theorem StdIsUnitSepData.subalgebraEndStep {k : Type} [Field k] {g g' : FlipCondition n k} (γ : StdIsUnitSepData H k) (δ : StdIsUnitSepKaData H k) (μ : subalgebraInProof_8 H k) (hm : MvPolynomialIsHomogeneousCondition H.L g) (e : g * g' = 1) :
    ∃ w, SubmoduleCenCondition H w ∧ ∃ s s', SubMatrixRelEqCases H w s s' ∧ s' * g ∈ G H ⊤ ⊤ := by
  obtain ⟨u, u1, v, v1, w, h⟩ := γ.mvPolynomialMembership_22 (Λ := ⊤) μ (Decompositions.baseElim γ.hasFDerivAtIdentity) hm e (fun _ _ _ a => (a trivial).elim)
    (mulIff_4.2 fun _ _ _ a => (a trivial).elim)
  obtain ⟨ω, oneMemPow, powBoundInProof⟩ := γ.hasFDerivAtIdentity.valueNonneg_61 ⊤ 1 fun k => w (Pi.single k 1) ⬝ᵥ 1
  obtain ⟨s, s1, w', s2, rfl⟩ := γ.existsSubring oneMemPow
  obtain ⟨u', primrecGtUnpair, wittVector, -⟩ := γ.mulEqOne (gMembership_2 u1)
  obtain ⟨r, -, r2, -⟩ := γ.mulEqOne (mul_mem (gMembership_2 v1) s1)
  have h1 := h.mul s2
  have e1 := Decompositions.mulEqOne_6 (Decompositions.mulEqOne_6 wittVector e) r2
  rw [← mul_assoc (u * g)] at e1
  choose b hb using γ.hasFDerivAtIdentity.base.1
  choose a ha using fun j => Decompositions.valueNeZero_27 e1 (b j)
  obtain ⟨z, hz⟩ : ∃ z : Fin l → kˣ, ∀ j, (u * g * v * s) (a j) (b j) * z j = 1 :=
    ⟨fun j => (Units.mk0 _ (ha j))⁻¹, fun j => mul_inv_cancel₀ (ha j)⟩
  have t1 := mul_mem (mul_mem (gMembership_2 v1) s1) (gMembership (Decompositions.logBoundMemSubring z))
  obtain ⟨t, t2, t3Impl, -⟩ := γ.mulEqOne t1
  have h2 : ProjectiveVarietiesCondition H (w'.trans w) _ := h1.mul (Decompositions.reflInProof (Decompositions.logBoundMemSubring z))
  have e2 := Decompositions.mulEqOne_6 (Decompositions.mulEqOne_6 wittVector e) t3Impl
  have prodEqMul := ((γ.submoduleBound_2 (gMembership_2 u1)).1.mul hm).mul (γ.submoduleBound_2 t1).1
  rw [← mul_assoc (u * g), ← mul_assoc (u * g)] at e2 prodEqMul
  have x2Impl := existsSubmoduleMatrixImp (h2.fderivIdentity e2) (mul_eq_one_comm.1 e2)
  refine ⟨_, γ.hasFDerivAtIdentity.singleEqDiagonal (existsSubmoduleMatrixImp h1 e1) x2Impl fun y p => (powBoundInProof y p).trans_eq ?_, _, _, ⟨e2, prodEqMul, h2, fun i j c p q => ?_⟩, ?_⟩
  · show w' y ⬝ᵥ _ = w (w' y) ⬝ᵥ 1
    conv_rhs => rw [pi_eq_sum_univ' (w' y), map_sum, sum_dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [map_zsmul, smul_dotProduct, smul_eq_mul]
  · have j0Impl : H.wt j ≠ 0 := by simp [p]
    obtain rfl := H.one j (b c)      (p.trans (hb c).symm) j0Impl
    obtain rfl : a c = i := by_contra fun f => ha c (h1.scalarColumnImage j0Impl q _ f)
    rw [Decompositions.logBound_4, mul_diagonal, p, Decompositions.singleIdentity_13, hz]
  · have := mul_mem (mulMemTop δ (prodEqMul.fderivIdentity e2) (mul_eq_one_comm.1 e2) (h2.fderivIdentity e2) x2Impl (fun _ _ => AddSubgroup.mem_top _) primrecGtUnpair) t2
    rwa [mul_assoc (u * g), mul_assoc (u * g), mul_assoc, mul_assoc (u * g), t3Impl, mul_one, mul_assoc, ← mul_assoc u', mul_eq_one_comm.1 wittVector,
      one_mul] at this

open TensorProduct in
theorem Std.algebraMapEqAdjoin (σ : Std H) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b)) {K : Type} [Field K] [CharZero K] {t t' : FlipCondition n K} (s : SubMatrixRelEqCases H w t t') :
    ∃ g g' : FlipCondition n ℚ, SubMatrixRelEqCases H w g g' := by
  obtain ⟨c, hc⟩ := Decompositions.existsIsUnitFactorial_3 σ
  obtain ⟨e1, e2⟩ := SubMatrixRelEqCases.toPIdentity ((hc c le_rfl ℚ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit).map (algebraMap ℚ (K ⊗[ℚ] K))) hw
    (s.map Algebra.TensorProduct.includeLeftRingHom) (s.map (Algebra.TensorProduct.includeRight (R := ℚ)).toRingHom)
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ K).injective)
  have q : ∀ a : K, a ⊗ₜ[ℚ] (1 : K) = 1 ⊗ₜ a → algebraMap ℚ K (f a) = a := fun a e => by
    simpa [show f 1 = 1 by simpa using LinearMap.congr_fun hf 1, Algebra.smul_def] using
      congrArg (fun z => TensorProduct.lid ℚ K (f.rTensor K z)) e
  refine ⟨t.map f, t'.map f, SubMatrixRelEqCases.comapSubmodule (fun _ : Unit => algebraMap ℚ K) (fun a e => (map_eq_zero _).1 (e ())) fun _ => ?_⟩
  rwa [show (algebraMap ℚ K).mapMatrix (t.map f) = t from Matrix.ext fun a b => q _ (congrFun₂ e1 a b),
    show (algebraMap ℚ K).mapMatrix (t'.map f) = t' from Matrix.ext fun a b => q _ (congrFun₂ e2 a b)]
theorem Std.mvPolynomialNeZero_4 (σ : Std H) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b))
    (h : ∀ c : ℕ, ∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : FlipCondition n k, SubMatrixRelEqCases H w g g') : ∃ g g' : FlipCondition n ℚ, SubMatrixRelEqCases H w g g' := by
  choose k inst u g g' h using h
  obtain ⟨p, hp, -, d⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal (∀ c, k c)) ((nonZeroDivisors ℤ).map (Int.castRingHom _))
    (Set.disjoint_left.2 (by
      rintro _ a ⟨z, b, rfl⟩
      exact (isUnitIdentity (u z.natAbs) (nonZeroDivisors.ne_zero b) le_rfl).ne_zero (congrFun (Ideal.mem_bot.1 a) _)))
  let K := FractionRing ((∀ c, k c) ⧸ p)
  let φ := (algebraMap _ K).comp (Ideal.Quotient.mk p)
  have : CharZero K := charZero_of_inj_zero fun z e => by_contra fun f => Set.disjoint_left.1 d (Ideal.Quotient.eq_zero_iff_mem.1
    (IsFractionRing.to_map_eq_zero_iff.1 ((map_natCast φ z).trans e))) ⟨z, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast f), map_natCast _ z⟩
  exact σ.algebraMapEqAdjoin hw ((SubMatrixRelEqCases.comapSubmodule (g := of fun a b c => g c a b) (g' := of fun a b c => g' c a b) (Pi.evalRingHom k) (fun _ => funext) h).map φ)
def aevalEqPolynomial_2 (r : R) (δ : FlipCondition n ℤ) : FlipCondition n R := r • δ.map (Int.cast : ℤ → R)
theorem mapMatrixIdentity_22 {R' : Type} [CommRing R'] (φ : R →+* R') (r : R) (δ : FlipCondition n ℤ) : φ.mapMatrix (aevalEqPolynomial_2 r δ) = aevalEqPolynomial_2 (φ r) δ := by
  ext; simp [aevalEqPolynomial_2]
theorem SubMatrixRelEqCases.cardBound {N : ℤ} {δ δ' : FlipCondition n ℤ} (inlInr_2 : N ≠ 0) (h : SubMatrixRelEqCases H w (aevalEqPolynomial_2 (N : ℚ)⁻¹ δ) (aevalEqPolynomial_2 (N : ℚ)⁻¹ δ')) {r : R} (e : N * r = 1) :
    SubMatrixRelEqCases H w (aevalEqPolynomial_2 r δ) (aevalEqPolynomial_2 r δ') := by
  have k : ∀ {R : Type} [CommRing R] {r : R}, N * r = 1 → ∃ φ : Localization.Away N →+* R, φ (IsLocalization.Away.invSelf N) = r :=
    fun {R} _ r e => ⟨IsLocalization.Away.lift N (g := Int.castRingHom R) (IsUnit.of_mul_eq_one r e), (IsUnit.of_mul_eq_one r e).mul_left_cancel (by
      rw [e, ← map_intCast (IsLocalization.Away.lift (S := Localization.Away N) N (g := Int.castRingHom R) (IsUnit.of_mul_eq_one r e)), ← map_mul,
        ← eq_intCast (algebraMap ℤ (Localization.Away N)), IsLocalization.Away.mul_invSelf, map_one])⟩
  obtain ⟨φ, rfl⟩ := k e
  obtain ⟨ψ, f⟩ := k (mul_inv_cancel₀ (Int.cast_ne_zero.2 inlInr_2 : (N : ℚ) ≠ 0))
  rw [← mapMatrixIdentity_22, ← mapMatrixIdentity_22]
  refine (SubMatrixRelEqCases.comapSubmodule (fun _ : Unit => ψ) (fun a z => ?_) fun _ => by rwa [mapMatrixIdentity_22, mapMatrixIdentity_22, f]).map φ
  obtain ⟨⟨b, t⟩, q⟩ := IsLocalization.surj (Submonoid.powers N) a
  have := congrArg ψ q
  rw [map_mul, z (), zero_mul, eq_intCast, map_intCast, eq_comm, Int.cast_eq_zero] at this
  exact (IsLocalization.map_units _ t).mul_left_eq_zero.1 (q.trans (by rw [this, map_zero]))
theorem Std.fullEqSingle (σ : Std H) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b)) : ∃ c₀, ∀ c : ℕ, c₀ ≤ c → ∃ δ δ' : FlipCondition n ℤ,
    (∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : FlipCondition n k, SubMatrixRelEqCases H w g g') →
      ∀ (R : Type) [CommRing R] (r : R), c.factorial * r = 1 → SubMatrixRelEqCases H w (aevalEqPolynomial_2 r δ) (aevalEqPolynomial_2 r δ') := by
  by_cases h : ∃ g g' : FlipCondition n ℚ, SubMatrixRelEqCases H w g g'
  · obtain ⟨g, g', h⟩ := h
    obtain ⟨c₀, hc⟩ := Finite.exists_le fun p : Fin n × Fin n => (g p.1 p.2).den + (g' p.1 p.2).den
    refine ⟨c₀, fun c e => ?_⟩
    have k : ∀ g : FlipCondition n ℚ, (∀ a b, (g a b).den ≤ c) → ∃ δ, aevalEqPolynomial_2 ((c.factorial : ℤ) : ℚ)⁻¹ δ = g := fun g p => by
      choose z hz using fun a b => Nat.dvd_factorial (g a b).den_pos (p a b)
      refine ⟨of fun a b => (g a b).num * z a b, Matrix.ext fun a b => ?_⟩
      show _ * (((g a b).num * z a b : ℤ) : ℚ) = _
      rw [inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast c.factorial_ne_zero), hz a b]
      push_cast
      rw [mul_right_comm, Rat.den_mul_eq_num]
    obtain ⟨δ, rfl⟩ := k g fun a b => (le_of_add_le_left (hc (a, b))).trans e
    obtain ⟨δ', rfl⟩ := k g' fun a b => (le_of_add_le_right (hc (a, b))).trans e
    exact ⟨δ, δ', fun _ R _ r f => h.cardBound (by exact_mod_cast c.factorial_ne_zero) (by exact_mod_cast f)⟩
  · obtain ⟨c₀, hc⟩ := not_forall.1 (mt (σ.mvPolynomialNeZero_4 hw) h)
    exact ⟨c₀, fun c e => ⟨0, 0, fun ⟨k, i, u, s⟩ =>
      (hc ⟨k, i, isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial e)) u, s⟩).elim⟩⟩

theorem comapIdentityConnectedComponentIn : SubfieldCountableCondition := fun n l H σ => by
  obtain ⟨c1, c0, h1⟩ := σ.existsIsUnitFactorial
  obtain ⟨c2, h2⟩ := ringHomEqP (H := H)
  have := σ.ofInjOnRange.to_subtype
  choose c3Impl D D' hD using fun w : {w | SubmoduleCenCondition H w} => σ.fullEqSingle w.2.1
  obtain ⟨ofNatCond, h4⟩ := Finite.exists_le c3Impl
  obtain ⟨c, e1, e2, e3Impl⟩ : ∃ c, c1 ≤ c ∧ c2 ≤ c ∧ ∀ w, c3Impl w ≤ c := ⟨c1 + c2 + ofNatCond, by omega, by omega, fun w => (h4 w).trans le_add_self⟩
  refine ⟨c, c0.trans_le e1, fun _ => ⟨((Set.toFinite {w : {w | SubmoduleCenCondition H w} | ∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧
    ∃ g g' : FlipCondition n k, SubMatrixRelEqCases H w.1 g g'}).image fun w => D w c (e3Impl w)).toFinset, ?_, fun R _ _ ok g => ?_⟩⟩
  · simp only [Set.Finite.mem_toFinset]
    rintro _ ⟨w, a, rfl⟩ i j f
    have z : (c.factorial : ℚ) ≠ 0 := by exact_mod_cast c.factorial_ne_zero
    rw [← w.2.2.2 (H.wt j), not_not.1 (mt ((hD w c (e3Impl w) a ℚ _ (mul_inv_cancel₀ z)).mon i j) (by simpa [aevalEqPolynomial_2, z] using f))]
  simp only [Set.Finite.mem_toFinset]
  obtain ⟨γ, δ⟩ := h1 c e1 R ok.unit'
  obtain ⟨r, hr⟩ := ok.unit'.exists_right_inv
  have q : ∀ (d : FlipCondition n ℤ) k, (c.factorial : R) • g = d.map (Int.cast : ℤ → R) * k ↔ g = aevalEqPolynomial_2 r d * k := fun d k => by
    rw [aevalEqPolynomial_2, smul_mul_assoc]
    exact ⟨fun e => by rw [← e, smul_smul, mul_comm, hr, one_smul], fun e => by rw [e, smul_smul, hr, one_smul]⟩
  simp only [q, valuationIdentityIdentity_5 γ.two]
  refine ⟨fun h => ?_, ?_⟩
  swap
  · rintro ⟨_, ⟨⟨w, a, rfl⟩, k, b, rfl⟩, -⟩
    have s := hD w c (e3Impl w) a R r hr
    exact ⟨(IsUnit.of_mul_eq_one _ s.inv).mul (γ.lieInProof_4 b).1, s.hm.mul (γ.lieInProof_4 b).2⟩
  let φ := IsLocalRing.residue R
  have u : IsUnit (c.factorial : IsLocalRing.ResidueField R) := map_natCast φ _ ▸ ok.unit'.map φ
  obtain ⟨g', e⟩ := h.1.exists_right_inv
  obtain ⟨w, w1Impl, s, s', s1, s2⟩ := (γ.map φ).subalgebraEndStep (δ.map φ) (h2 c e2 _ u) (mapMatrixInProof_6 φ h.2) (by rw [← map_mul, e, map_one])
  have t := hD ⟨w, w1Impl⟩ c (e3Impl _) ⟨_, _, u, _, _, s1⟩ R r hr
  have k1Impl := γ.lift (Λ := ⊤) δ φ IsLocalRing.residue_surjective ((t.hm.fderivIdentity t.inv).mul h.2) (Decompositions.mulEqOne_6 (mul_eq_one_comm.1 t.inv) e)
    (fun _ _ a => (a trivial).elim) (fun _ _ a => (a trivial).elim) (by rwa [map_mul, ← (SubMatrixRelEqCases.toPIdentity (δ.map φ) w1Impl.1 s1 (t.map φ)).2])
  refine ⟨_, ⟨⟨⟨w, w1Impl⟩, ⟨_, _, u, _, _, s1⟩, rfl⟩, _, k1Impl, by rw [← mul_assoc, t.inv, one_mul]⟩, ?_⟩
  rintro _ ⟨⟨⟨v, v1⟩, a, rfl⟩, k, b, rfl⟩
  obtain ⟨k', b1Impl, b2Impl, -⟩ := γ.mulEqOne b
  have k2Impl := mul_mem k1Impl b1Impl
  rw [mul_assoc, mul_assoc, b2Impl, mul_one] at k2Impl
  have k3 := (γ.map φ).submoduleMatrixInvInvMem (δ.map φ) (mapMatrixMemTop φ γ.two k2Impl) (mapMatrixInProof_4 φ ((t.mon.fderivIdentity t.inv).mul (hD _ c (e3Impl _) a R r hr).mon))
  obtain rfl : v = w := AddEquiv.ext fun y => w.symm_apply_eq.1 (LinearMap.congr_fun (σ.oneIdentity_72 (Decompositions.baseElim σ) k3 fun z p =>
    ⟨(σ.rangeMembership k3).1 z p.1, trivial, p.2.2.trans_eq ((v1.2.2 z).symm.trans ((congrArg (· ⬝ᵥ 1) (w.apply_symm_apply _)).symm.trans (w1Impl.2.2 _)))⟩) y)
  rfl

end PureShimura.ChevalleyGroups
