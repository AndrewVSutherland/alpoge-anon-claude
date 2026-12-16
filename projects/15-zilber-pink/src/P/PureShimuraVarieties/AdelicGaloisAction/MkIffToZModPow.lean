import P.PadicFrobeniusMethod.FrobeniusEigenvalues.UVal
import P.SpecialClosureComplexity.AuxiliaryModularForms.ToFilterTendstoPiNhds

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicPlaces.M
open Matrix PureShimura.AdelicGaloisAction PureShimura.Z.subringInProof PadicInt
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (totalDegreeEqAeval)
variable {p n j : ℕ} [hp : Fact p.Prime] {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {σ τ : valuationSubringArithmeticAction} {x x' y y' : MatrixMvPolynomialCondition D.n ℝ} {u w : ℕ → FlipCondition D.n ℤ} {M : ℕ}
  {γ : memPts D.n}

def fractionRingAlgebraMap (j : ℕ) : FlipCondition n ℤ_[p] →+* FlipCondition n (ZMod (p ^ j)) := (toZModPow j).mapMatrix
def algebraMapEqSingle (N : ℕ) : FlipCondition n ℤ →+* FlipCondition n (ZMod N) := (Int.castRingHom _).mapMatrix
def residueIdentity : FlipCondition n ℤ →+* FlipCondition n ℤ_[p] := (Int.castRingHom _).mapMatrix
lemma residueIdentity_2 (A : FlipCondition n ℤ) : fractionRingAlgebraMap j (residueIdentity (p := p) A) = algebraMapEqSingle _ A := Matrix.ext fun _ _ => map_intCast (toZModPow j) _
lemma powIff_29 {a b : FlipCondition n ℤ_[p]} : (∀ k k', (p : ℤ_[p]) ^ j ∣ a k k' - b k k') ↔ fractionRingAlgebraMap j a = fractionRingAlgebraMap j b := by
  simp only [← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact Matrix.ext_iff
lemma xEqY_32 {a b : FlipCondition n ℤ_[p]} (h : ∀ j, fractionRingAlgebraMap j a = fractionRingAlgebraMap j b) : a = b := Matrix.ext fun k k' =>
  ext_of_toZModPow.1 fun j => congrFun (congrFun (h j) k) k'
lemma powIffPowDvdPowEq {i : ℕ} {a b : FlipCondition n ℤ_[p]} (l : i ≤ j) (h : fractionRingAlgebraMap j a = fractionRingAlgebraMap j b) : fractionRingAlgebraMap i a = fractionRingAlgebraMap i b :=
  powIff_29.1 fun k k' => (pow_dvd_pow _ l).trans (powIff_29.2 h k k')
lemma normIff_7 {a b : FlipCondition n ℤ_[p]} : fractionRingAlgebraMap j a = fractionRingAlgebraMap j b ↔ ∀ k k', ‖(a - b) k k'‖ ≤ (p : ℝ) ^ (-j : ℤ) := by
  simp only [← powIff_29, norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton, Matrix.sub_apply]
lemma normStrictBound_5 {ε : ℝ} (e : 0 < ε) : ∃ j, ∀ a b : FlipCondition n ℤ_[p], fractionRingAlgebraMap j a = fractionRingAlgebraMap j b → ∀ k k', ‖(a - b) k k'‖ < ε :=
  (exists_pow_neg_lt p e).imp fun _ l _ _ h k k' => (normIff_7.1 h k k').trans_lt l
lemma inlGtInr : 0 < p ^ j := pow_pos hp.out.pos j
lemma measurableGtMvPolynomial : 0 < 3 * p ^ j := Nat.mul_pos three_pos inlGtInr
variable {a b : FlipCondition D.n ℤ_[p]}
lemma mk_iff : intermediateFieldMatrix C σ y y' a ↔ ∃ w, C.SrcTgtCoreConditionToRData σ y y' w ∧ ∀ j, fractionRingAlgebraMap j a = algebraMapEqSingle _ (w (p ^ j)) :=
  exists_congr fun w => and_congr_right fun _ => forall_congr' fun j => (powIff_29 (b := residueIdentity (w (p ^ j)))).trans (by rw [residueIdentity_2])
omit hp in
lemma zModIdentity (m : C.SrcTgtCoreConditionToRData σ y y' u) {N : ℕ} (M0 : 0 < M) (d : N ∣ M) : expSym N (u N) (u M) := (C.wf _ _ _ _ m).2.2.2.1 N M M0 d
omit hp in
lemma toPIdentity (m : C.SrcTgtCoreConditionToRData σ y y' u) (m' : C.SrcTgtCoreConditionToRData σ y y' w) {N : ℕ} (inlInr_2 : 0 < N) : expSym N (w N) (u N) := by
  obtain ⟨β, b, e, c⟩ := (linExpSym C).valuationStrictBound m (one_mem _) ((AutomorphicForms.P.arithmeticActionEqEval y).symm ▸ m' :)
  obtain rfl : β = 1 := congrArg Subtype.val (AutomorphicForms.P.vEqAlgebraicIndependent L.canonicalHeights dvd_rfl (C.wf _ _ _ _ m).2.1 ⟨β, b⟩ e.symm)
  simpa using c N inlInr_2
lemma powIdentity_205 (m : C.SrcTgtCoreConditionToRData σ y y' w) : ∃ a : FlipCondition D.n ℤ_[p], ∀ j, fractionRingAlgebraMap j a = algebraMapEqSingle _ (w (p ^ j)) := by
  have h : ∀ k k' i, (p : ℤ) ^ i ∣ w (p ^ (i + 1)) k k' - w (p ^ i) k k' := fun k k' i => by
    exact_mod_cast isSymmInProof (zModIdentity m inlGtInr (pow_dvd_pow p i.le_succ)) k k'
  exact ⟨fun k k' => ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub _ p (h k k')), fun j => Matrix.ext fun k k' =>
    toZModPow_ofIntSeq_of_pow_dvd_sub _ p (h k k') j⟩
lemma expSym_10 (h : intermediateFieldMatrix C σ y y' a) (m : C.SrcTgtCoreConditionToRData σ y y' u) (M0 : 0 < M) (d : p ^ j ∣ M) {A : FlipCondition D.n ℤ} (c : expSym M (u M) A) :
    fractionRingAlgebraMap j a = algebraMapEqSingle _ A := by
  obtain ⟨w, m', e⟩ := mk_iff.1 h
  exact (e j).trans (expSymIffCastRingHom.1 (expSym_2 (toPIdentity m m' inlGtInr) (expSym_2 (zModIdentity m M0 d) (expSym_4 d c))))
lemma aEqB_52 (h : intermediateFieldMatrix C σ y y' a) (h' : intermediateFieldMatrix C σ y y' b) : a = b := h.elim fun _ m => xEqY_32 fun _ =>
  (expSym_10 h m.1 inlGtInr dvd_rfl expSym_3).trans (expSym_10 h' m.1 inlGtInr dvd_rfl expSym_3).symm
lemma mulEqAdd_5 (h : intermediateFieldMatrix C σ x y a) (h' : intermediateFieldMatrix C τ y y' b) : intermediateFieldMatrix C (τ * σ) x y' (b * a) := by
  obtain ⟨w, m, e⟩ := mk_iff.1 h
  obtain ⟨w', m', e'⟩ := mk_iff.1 h'
  exact mk_iff.2 ⟨_, C.mul _ _ _ _ _ _ _ m m', fun j => by rw [map_mul, map_mul, e, e']⟩
lemma mk_one (m : y ∈ D.X) (g : γ ∈ D.subMembership 3) : intermediateFieldMatrix C 1 y (arithmeticAction γ y) (residueIdentity (p := p) γ.1) :=
  mk_iff.2 ⟨_, (linExpSym C).one' m g, fun _ => residueIdentity_2 _⟩
lemma invEqOfMulEqOneRightEq (h : intermediateFieldMatrix C σ y y' a) : ∃ b, intermediateFieldMatrix C σ⁻¹ y' y b ∧ b * a = 1 := by
  obtain ⟨w, m, e⟩ := mk_iff.1 h
  obtain ⟨w', m', c⟩ := C.inv _ _ _ _ m
  obtain ⟨b, e'⟩ := powIdentity_205 (p := p) m'
  exact ⟨b, mk_iff.2 ⟨_, m', e'⟩, xEqY_32 fun j => by
    rw [map_mul, e, e', ← map_mul, map_one, ← map_one (algebraMapEqSingle (p ^ j))]; exact expSymIffCastRingHom.1 (c _ inlGtInr)⟩
lemma adjoinRootMembership (h : intermediateFieldMatrix C σ y y' a) : y ∈ D.X ∧ y' ∈ D.X := h.elim fun _ m => ⟨(C.wf _ _ _ _ m.1).1, (C.wf _ _ _ _ m.1).2.1⟩
lemma residueIdentityIdentity_2 (g : γ ∈ D.subMembership 3) (h : intermediateFieldMatrix C σ y y a) (h' : intermediateFieldMatrix C σ (arithmeticAction γ y) (arithmeticAction γ y) b) : b * residueIdentity γ.1 = residueIdentity γ.1 * a :=
  aEqB_52 (σ := σ) (mulEqAdd_5 (mk_one (adjoinRootMembership h).1 g) h' :) (mulEqAdd_5 h (mk_one (adjoinRootMembership h).1 g) :)
lemma arithmeticActionResidueIdentity (g : γ ∈ D.subMembership 3) (h : intermediateFieldMatrix C σ y y a) : intermediateFieldMatrix C σ (arithmeticAction γ y) (arithmeticAction γ y) (residueIdentity γ.1 * (a * residueIdentity γ⁻¹.1)) := by
  have := mk_one (C := C) (p := p) (addSubgroupMembership g (adjoinRootMembership h).1) (inv_mem g)
  rw [arithmeticActionIdentity_2] at this
  exact (mulEqAdd_5 (mulEqAdd_5 this h) (mk_one (adjoinRootMembership h).1 g) :)
omit hp in
lemma algebraMapIdentity_2 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (x : MatrixMvPolynomialCondition D.n R) :
    f.mapMatrix (ad D.L R x) = ad D.L R' (f ∘ x) := by
  ext i k; simp [ad, Matrix.sum_apply]
omit hp in
lemma mapMatrixIdentity {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (g : FlipCondition n R) (x : MatrixMvPolynomialCondition n R) :
    f ∘ (g *ᵥ x) = f.mapMatrix g *ᵥ (f ∘ x) := funext fun i => RingHom.map_mulVec f g x i
lemma lieInProof_17 (h : intermediateFieldMatrix C σ y y' a) : Lie.IsUnitCondition D.L a := by
  obtain ⟨b, -, e⟩ := invEqOfMulEqOneRightEq h
  obtain ⟨w, m, r⟩ := mk_iff.1 h
  refine ⟨⟨⟨a, b, mul_eq_one_comm.1 e, e⟩, rfl⟩, fun x => xEqY_32 fun j => ?_⟩
  choose z hz using fun i => ZMod.intCast_surjective (toZModPow j (x i))
  have c : algebraMapEqSingle _ _ = algebraMapEqSingle _ _ := expSymIffCastRingHom.1 ((C.wf _ _ _ _ m).2.2.2.2 _ (inlGtInr (p := p) (j := j)) z).1
  rw [map_mul, map_mul, algebraMapEqSingle, algebraMapIdentity_2, algebraMapIdentity_2, mapMatrixIdentity, ← algebraMapEqSingle, ← r, show Int.castRingHom _ ∘ z = toZModPow j ∘ x from funext hz] at c
  rw [map_mul, map_mul, fractionRingAlgebraMap, algebraMapIdentity_2, algebraMapIdentity_2, mapMatrixIdentity]
  exact c
omit hp in
lemma existsExpSym_5 (M0 : 0 < M) (M3Impl : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (m : x ∈ D.X) {c₀} (n : C.θ M x c₀ ≠ 0)
    (h : ∀ i, σ (totalDegreeEqAeval (C.θ M) c₀ x i) = totalDegreeEqAeval (C.θ M) c₀ x i) : ∃ w, C.SrcTgtCoreConditionToRData σ x x w ∧ expSym M (w M) 1 := by
  obtain ⟨x', u, k, c⟩ := (C.ex M σ M0 M3Impl z).1 x m
  have q := (C.ex M σ M0 M3Impl z).2 _ _ _ k c
  obtain ⟨β, g, e⟩ := ((C.base M M0 M3Impl).1.sep _ q.2.1 _ m).1 (lamInProof_9 ((vEqZero_3 q _).2 n) n fun i => (h i).symm.trans (mapDivSubMembershipEq q _ i))
  have r := ((matrixEqZero_4 D (linExpSym C) _ _ _ _ k).2.2.1 β (subMembershipLePow M3Impl g)).1
  rw [← e] at r
  exact ⟨_, r, mul_one (1 : FlipCondition D.n ℤ) ▸ expSym_5 (zModEqOne g) c⟩
lemma existsNeIffModel {F : Subfield ℂ} (r : RationalPointInProof C F y) (f : ∀ z ∈ F, σ z = z) : ∃ a : FlipCondition D.n ℤ_[p], intermediateFieldMatrix C σ y y a := by
  obtain ⟨c₁, n⟩ := Function.ne_iff.1 ((b3Impl C).model.ne y r.1)
  obtain ⟨w, m, -⟩ := existsExpSym_5 three_pos dvd_rfl (f _ r.2.1) r.1 n fun i => f _ (r.2.2 i c₁)
  exact (powIdentity_205 m).imp fun a e => mk_iff.2 ⟨w, m, e⟩

omit hp in
theorem rep (subMembership : Z.SubringSubCondition) : PrimrecSubringCondition := fun D C p _ => by
  classical
  refine ⟨fun σ y y' w m => (powIdentity_205 m).imp fun a e => ⟨mk_iff.2 ⟨w, m, e⟩, fun b h => aEqB_52 h (mk_iff.2 ⟨w, m, e⟩)⟩,
    fun _ _ _ _ => lieInProof_17, fun F y r => ?_⟩
  choose! ρ h using fun σ f => existsNeIffModel (p := p) (σ := σ) r f
  refine ⟨ρ, h, aEqB_52 (h 1 fun _ _ => rfl) (by simpa [AutomorphicForms.P.arithmeticActionEqEval] using mk_one (C := C) (p := p) r.1 (one_mem _)),
    fun σ f τ g => aEqB_52 (h _ fun z m => (congrArg σ (g z m)).trans (f z m)) (mulEqAdd_5 (h τ g) (h σ f)), fun ε e => ?_⟩
  obtain ⟨j, hj⟩ := normStrictBound_5 (p := p) (n := D.n) e
  have M3Impl := dvd_mul_right 3 (p ^ j)
  obtain ⟨c₀, n0⟩ := Function.ne_iff.1 ((C.base _ measurableGtMvPolynomial M3Impl).1.model.ne y r.1)
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((b3Impl C).model.ne y r.1)
  refine ⟨insert (C.ζ (3 * p ^ j)) (Finset.univ.image (totalDegreeEqAeval (C.θ (3 * p ^ j)) c₀ y)), fun a ha => ?_, fun σ f k => hj _ _ ?_⟩
  · rcases Finset.mem_insert.1 ha with rfl | ha
    · exact (C.base _ measurableGtMvPolynomial M3Impl).2.tower_top F
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact ((subMembership D C _ 0 Fin.elim0 c₀ ⟨measurableGtMvPolynomial, ⟨1, M3Impl, fun i => i.elim0⟩, fun i => i.elim0⟩ y r.1 n0).2 c₁ (.inl i) n1).ringHom_of_comp_eq
      (RingHom.codRestrict (Subalgebra.val _).toRingHom F fun x => Algebra.adjoin_le (S := { F.toSubring with
        algebraMap_mem' := fun r => SubfieldClass.ratCast_mem F r }) (by rintro _ ⟨i, rfl⟩; exact r.2.2 i c₁) x.2) (RingHom.id _)
      (fun x y c => Subtype.ext (congrArg Subtype.val c :)) rfl
  obtain ⟨w, m, c⟩ := existsExpSym_5 measurableGtMvPolynomial M3Impl (k _ (Finset.mem_insert_self _ _)) r.1 n0 fun i =>
    k _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [expSym_10 (h σ f) m measurableGtMvPolynomial (dvd_mul_left _ _) c, map_one, map_one]

end PureShimura.PadicPlaces.M
