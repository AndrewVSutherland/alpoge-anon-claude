import P.IntegralShimuraModels.IntegralAffineCharts.LamDerivationMorInclusionData
import P.IntegralShimuraModels.EtaleCompletions.TransitionMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.hMap_20
open Matrix MvPolynomial NumberField PureShimura.matrixInProof_3 Subring DetIdentityAlgAlgebraicNumbersToData SubmoduleEqvCondition
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {W : DetIdentityAlgAlgebraicNumbersToData D C s K} {p : ℕ} [hp : Fact p.Prime] {v : valuationSubringInProof p} {𝓗 : Set (FlipCondition D.n ℚ)}
  {l N e M M' : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l} {R R' U B Z : Type} [CommRing R] [CommRing R'] [CommRing U] [CommRing B] [CommRing Z]
  {δ : W.CardSubMembershipCondition v M R} {a : EtaleCoordinates v C s M} {ι₀ : R →+* a.R} {δ' : W.CardSubMembershipCondition v M' R'} {x : a.R →+* v.V} {y : MatrixMvPolynomialCondition D.n ℝ}
  {E : Matrix (Fin s.N) (Fin D.n) ℂ} {i : Fin (C.r 3)} {f : Fin (C.r 3) → a.R}

theorem inrGtEqMatrix {k : Type} [Field k] [CharZero k] : IsUnit (p : k) := (Nat.cast_ne_zero.2 hp.out.ne_zero).isUnit
theorem powerSeriesIff (h : ∀ r, ¬ (p : a.R) ∣ r → ∃ x y E, a.subringInProof_3 x y E ∧ IsUnit (x r)) (k : ℕ) (r)
    (u : ∀ x y E, a.subringInProof_3 x y E → (x r : ℂ) / p ^ k ∈ v.V) : (p : a.R) ^ k ∣ r := by
  have p0 : (p : ℂ) ≠ 0 := inrGtEqMatrix.ne_zero
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    obtain ⟨r, rfl⟩ : (p : a.R) ∣ r := by_contra fun n => by
      obtain ⟨x, y, E, o, i⟩ := h r n
      rw [show x r = p * (p ^ k * ⟨_, u x y E o⟩) from Subtype.ext (by simp; field_simp; ring)] at i
      exact v.lt.ne ((v.V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_left i))
    exact pow_succ' (p : a.R) k ▸ mul_dvd_mul_left _ (ih r fun x y E o => by convert u x y E o using 1; simp; field_simp; ring)
omit hp in
theorem isIntegrallyClosedIsIntegralIffMem (b : 𝓞 K) : ((b : K) : ℂ) ∈ v.V :=
  let ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((b.isIntegral_coe.map K.val.toRingHom.toIntAlgHom).tower_top (A := v.V))
  (show w.1 = (b : K) from e) ▸ w.2
theorem finrankBoundSubring_2 (hs : SrcCompatAevalIffTgtData a δ ι₀) (o : a.subringInProof_3 x y E) : W.Pt y ((comapIffValuation_3 v (x.comp ι₀)).comp δ.φ) := ((hs.on x y E).1 o).1.finrankBound δ.mulMemToSubmodule.le
variable (A : W.FinFiniteDimensionalAlgebraicData H N)
theorem toPIdentityLamBoundEq (hs : SrcCompatAevalIffTgtData a δ ι₀) (o : a.subringInProof_3 x y E) (b : 𝓞 K) : (x (ι₀ (δ.φ (codRestrictDual A _ b))) : ℂ) = (b : K) :=
  (finrankBoundSubring_2 hs o _).toPIdentity (A.lamBound_11 (finrankBoundSubring_2 hs o).zModIff b)
theorem isForm_6 (hf : ∀ l, f l * ι₀ (δ.φ (dualInProof_2 A _ i)) = ι₀ (δ.φ (dualInProof_2 A _ l))) : f (W.i δ.j) * ι₀ (δ.φ (dualInProof_2 A _ i)) = 1 := by
  rw [hf, dualEqOne_2, map_one, map_one]
theorem subringClosure_4 {b : EtaleCoordinates v C s 3} {ι : R →+* b.R} {f : Fin (C.r 3) → b.R} (hf : ∀ l, f l * ι (δ.φ (dualInProof_2 A _ i)) = ι (δ.φ (dualInProof_2 A _ l))) (r : R) :
    CharZeroIsAlgebraicCondition_5 b f (ι r) := fun F _ _ z => by
  set L := Subring.closure (z '' (Set.range f ∪ {c | ∀ i, b.d i c = 0}))
  let k : Subfield F := { (Subalgebra.algebraicClosure L F).toSubring with inv_mem' := fun _ h => IsAlgebraic.inv h }
  have lieLeNorm : ∀ a c, a * c = 1 → z c ∈ k → z a ∈ k := fun a c u w =>
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, u, map_one] : z a * z c = 1) ▸ inv_mem w
  have fkImpl : ∀ l, z (f l) ∈ k := fun l => isAlgebraic_algebraMap (⟨_, subset_closure ⟨_, .inl ⟨l, rfl⟩, rfl⟩⟩ : L)
  have m := aMemT_3 A (T := k.toSubring.comap ((z.comp ι).comp δ.φ)) (fun a c u => lieLeNorm _ _ (by rw [← map_mul, ← map_mul, u, map_one, map_one]))
    (fun a => (a.isIntegral.map_of_comp_eq (Int.castRingHom L) (((z.comp ι).comp δ.φ).comp (codRestrictDual A _)) (RingHom.ext_int _ _)).isAlgebraic)
    fun l => show z _ ∈ k from hf l ▸ map_mul z _ _ ▸ mul_mem (fkImpl l) (lieLeNorm _ _ (by rw [mul_comm, hf, dualEqOne_2, map_one, map_one]) (fkImpl _))
  have : Algebra.IsAlgebraic L (Subalgebra.algebraicClosure L F) := ⟨fun x => (isAlgebraic_algHom_iff (Subalgebra.val _) Subtype.val_injective).1 x.2⟩
  exact IsIntegral.trans_isAlgebraic L (S := Subalgebra.algebraicClosure L F) (isIntegralInProof_68 δ.grImpl.1 (z.comp ι) k
    (fun _ => eval₂_mem (s := k.toSubring.comap (z.comp ι)) (fun _ _ => intCast_mem _ _) fun _ => m _) r)
variable (V : W.PrimeSubgroupEquivEtaleLamToData N v) (sat : IsAlgClosedIntermediateField) (hs : SrcCompatAevalIffTgtData a δ ι₀)
include V sat hs
theorem isUnitInProof_70 {b : 𝓞 K} (h : v.V.valuation (b : K) = 1) : IsUnit (ι₀ (δ.φ (codRestrictDual A _ b))) := by
  have := a.tendstoGtCompletion
  have n : ((b : K) : ℂ) ≠ 0 := fun e => by simp [e] at h
  obtain ⟨z, u⟩ := V.pr.2.2.2 _ (inv_mem (b : K).2) ((v.V.valuation_le_one_iff _).1 (by simp [h]))
  refine isUnit_of_mul_isUnit_left (y := z) (Ideal.isUnit_of_sub_one_mem_jacobson_bot _ (IsAdicComplete.le_jacobson_bot
    (Ideal.span {(p : a.R)}) (Ideal.mem_span_singleton.2 (pow_one (p : a.R) ▸ powerSeriesIff (sat _ _ _ _ W _ H N A p v V M R δ a ι₀ hs).1 1 _
      fun x y E o => ?_))))
  convert neg_mem (mul_mem (isIntegrallyClosedIsIntegralIffMem b) u) using 1
  simp [-RingHom.coe_comp, toPIdentityLamBoundEq A hs o]; field_simp; ring
theorem powDvdSub_10 {b : 𝓞 K} {z : ℤ} {k : ℕ} (u : (((b : K) : ℂ) - z) / p ^ k ∈ v.V) (ξ : a.R →+* Z) :
    (p : Z) ^ k ∣ ξ (ι₀ (δ.φ (codRestrictDual A _ b))) - z := by
  simpa using map_dvd ξ (powerSeriesIff (sat _ _ _ _ W _ H N A p v V M R δ a ι₀ hs).1 k (ι₀ (δ.φ (codRestrictDual A _ b)) - z) fun x y E o => by
    simpa [-RingHom.coe_comp, toPIdentityLamBoundEq A hs o] using u)
omit V sat hs

variable [Algebra B U] [IsLocalization.Away (p : B) U] {Q : Subring (𝓗 → W.F)} {μ : ↥(W.S δ.j ⊔ coeffEqSupport W.F (subringInProof_98 v)) →+* Q} {G : Fin (C.r 3) → Q}
  {ι : a.R →+* B} {η : Q →+* U} {g : Fin (C.r 3) → B} {w : U}
omit hp in
variable (U) in
theorem natDegreeEqQ (x : B →+* Z) (u : IsUnit (p : Z)) : ∃ z : U →+* Z, ∀ b, z (algebraMap B U b) = x b :=
  ⟨_, IsLocalization.Away.lift_eq (p : B) (map_natCast x p ▸ u)⟩
variable (ι η) in
def subringInProof_3 (x : B →+* v.V) (y : MatrixMvPolynomialCondition D.n ℝ) (β : FlipCondition D.n ℚ) : Prop := (∃ E, a.subringInProof_3 (x.comp ι) y E) ∧ ∃ (h : β ∈ 𝓗) (z : U →+* ℂ),
  (∀ b, z (algebraMap B U b) = x b) ∧ ∀ q : Q, W.subringInProof_10 y (q.1 ⟨β, h⟩) (z (η q))
variable (T : SubringEtaleLamEtaleRegData Q μ G) (sq : ∀ r, η (μ (inclusion le_sup_left r)) = algebraMap B U (ι (ι₀ (δ.φ r))))
  (hg : ∀ l, algebraMap B U (g l) = w * η (G l))
include T sq hg
theorem dualSubring {Y o m e₀} (prodEqZero : W.SubmoduleParSubalgebraMatrixBindData (T := Y) o m e₀) (hf : ∀ l, f l * ι₀ (δ.φ (dualInProof_2 A _ i)) = ι₀ (δ.φ (dualInProof_2 A _ l))) :
    MatrixSubringCondition_25 a ι (subringInProof_3 ι η) g o m e₀ f := by
  rintro x y β I τ ϑ ⟨-, b, z, hz, ev⟩ addBound_2 cc h j l
  obtain ⟨τ', t1, t2⟩ := prodEqZero y τ addBound_2.2.2.1
  have := NoZeroDivisors.to_isDomain (IntegralExpansions.matrixInProof_9 Y ℂ)
  obtain ⟨z0, t3Impl⟩ := t2 _ (A.intermediateFieldNeZero_5 (j := δ.j) (ev 1).1 fun r u => (T.mu (inclusion le_sup_left ⟨r, u⟩) _ ▸ ev _ :).zModIff)
  obtain ⟨θ, k⟩ := natDegreeEqQ U ϑ (map_natCast (algebraMap ℂ (IntegralExpansions.matrixInProof_9 Y ℂ)) p ▸ inrGtEqMatrix.map _)
  let χ : Q →+* W.L (o.pr y) := ((Pi.evalRingHom _ (⟨_, b⟩ : 𝓗)).comp Q.subtype).codRestrict _ fun q => (ev q).zModIff
  have c : ∀ q, MvPowerSeries.constantCoeff (θ.comp η q) = MvPowerSeries.constantCoeff (τ'.comp χ q) := fun q =>
    (RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (p : B)) (j := MvPowerSeries.constantCoeff.comp θ) (k := z)
      (RingHom.ext fun r => ((congrArg _ (k r)).trans (cc r)).trans (hz r).symm)) _).trans ((t1 _).trans (ev q).2.2).symm
  have al : ∀ r O, r.1 ∈ coeffEqSupport W.F O → (θ.comp η).comp μ r = (τ'.comp χ).comp μ r := fun r O u => algebraMapEqHahnSeries_4 (ε := MvPowerSeries.constantCoeff)
    (fun _ => rfl) (isAlgebraicInProof_64 u) (c _)
  have key := RingHom.congr_fun (distLeAdd.T.letIToAlgebraEq T.etaleLam.1 _ (RingHom.ker_ne_top MvPowerSeries.constantCoeff) (θ.comp η) (τ'.comp χ)
    (monotoneLeMapSupEq (ringHomEqLocusEq A (fun r => al _ _ (A.toSubringMembership_4 ⊤ r)) fun l => mul_right_cancel₀ (b := τ (m.z (e₀ (W.i δ.j))))
      (fun e => z0 ((addBound_2.2.2.1 _).symm.trans (e ▸ map_zero _))) ?_) (RingHom.ext fun r => al _ _ r.2))
    fun q => (RingHom.sub_mem_ker_iff _).2 (c q))
  · rw [← k, ← k, hg, hg, map_mul, map_mul, ← t3Impl β l (χ (G l)) (T.g l _), ← t3Impl β j (χ (G j)) (T.g j _), show θ (η (G j)) = τ' _ from key _,
      show θ (η (G l)) = τ' _ from key _]
    ring
  refine Eq.trans ?_ (t3Impl 1 l _ ((T.mu _ _).trans (by rw [map_one]; rfl))).symm
  rw [show ((θ.comp η).comp μ).comp _ _ = _ from (congrArg θ (sq _)).trans (k _), ← hf, map_mul, map_mul, mul_right_comm, h, mul_right_comm,
    ← map_mul, ← map_mul, isForm_6 A hf]
  simp
variable (t : Stab v C e 𝓗) (isUnitInProof : IsUnit w)
include V sat hs t isUnitInProof
include A in
theorem existsSubtypeRingHom (powBoundInProof_141 : SubringValuationSubringCondition) (k : Type) [Field k] [CharZero k] (O : ValuationSubring k) (x : B →+* O) :
    ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x (g l) ≠ 0 ∧ ∀ l', x (g l) ∣ x (g l') := by
  obtain ⟨z, hz⟩ := natDegreeEqQ (p := p) U (O.subtype.comp x) inrGtEqMatrix
  obtain ⟨β, b⟩ := T.pr _ (RingHom.ker_isPrime (z.comp η))
  let pr := ((Pi.evalRingHom _ β).comp Q.subtype).rangeRestrict
  obtain ⟨ζ, k⟩ : ∃ ζ : _ →+* k, ∀ q, ζ (pr q) = z (η q) := ⟨pr.liftOfSurjective (RingHom.rangeRestrict_surjective _)
    ⟨z.comp η, fun q u => b q (congrArg Subtype.val u)⟩, RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  have r : ∀ c (r : W.S δ.j), c.1 = r.1 → ζ c = x (ι (ι₀ (δ.φ r))) := fun c r u => (congrArg ζ (show c = pr (μ (inclusion le_sup_left r)) from
    Subtype.ext (u.trans (T.mu (inclusion le_sup_left r) β).symm))).trans ((k _).trans ((congrArg z (sq r)).trans (hz _)))
  obtain ⟨S, m, h⟩ := powBoundInProof_141 _ _ _ _ W _ H N A p v V δ.j _ β _ (pr ∘ G) _ (t _ β.2).1 (fun c u => ⟨_, T.mu (inclusion le_sup_left ⟨c, u⟩) β⟩)
    (fun l => (T.g l β).trans (div_eq_inv_mul _ _)) _ O ζ (fun c u => r c ⟨_, u⟩ rfl ▸ Subtype.prop _)
    (fun c b u n => r c (codRestrictDual A _ b) u ▸ (O.valuation_eq_one_iff _).1 (((isUnitInProof_70 A V sat hs n).map ι).map x)) (by_contra fun n =>
      RingHom.ker_ne_top (ζ.comp pr) (top_le_iff.1 (T.sp.ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun l => by_contra fun u => n ⟨l, u⟩)))))
  have e : ∀ l, (x (g l) : _) = z w * ζ ((pr ∘ G) l) := fun l => (hz _).symm.trans (by rw [hg, map_mul, ← k]; rfl)
  refine ⟨S, m, fun l u => ⟨fun n => mul_ne_zero (isUnitInProof.map z).ne_zero (h l u).1 ((e l).symm.trans (congrArg _ n)),
    fun l' => ⟨⟨_, (h l u).2 l'⟩, Subtype.ext ((e l').trans (Eq.trans ?_ (congrArg (· * _) (e l).symm)))⟩⟩⟩
  rw [mul_assoc, mul_div_cancel₀ _ (h l u).1]
theorem expSym_18 (algebraizeAlgebraMap : RangeEtaleCondition) {δ' : W.CardSubMembershipCondition v 3 R'} {b : EtaleCoordinates v C s 3} {ι₁ : R' →+* b.R} (hb : SrcCompatAevalIffTgtData b δ' ι₁) {f : Fin (C.r 3) → b.R}
    (hf : ∀ l, f l * ι₁ (δ'.φ (dualInProof_2 A _ i)) = ι₁ (δ'.φ (dualInProof_2 A _ l))) : SubringCondition_8 a b ι (subringInProof_3 ι η) g i f := by
  obtain ⟨Y, _, lam, φ', d, c, h⟩ := subringMonomial (j' := δ'.j) A t T
  obtain ⟨Z, _, i₁, i₂, -, top, -, -, un, -⟩ := algebraizeAlgebraMap ℤ U R' (Int.castRingHom U) (Int.castRingHom R')
  obtain ⟨m, hm⟩ := h.ext Z (i₁.comp η) (i₂.comp δ'.φ)
  obtain ⟨n, u, o, eq⟩ := singleIdentity_2 top (δ'.g.map i₂ * m * δ.g⁻¹.map (((i₁.comp (algebraMap B U)).comp ι).comp ι₀))
  obtain ⟨⟨_, k, rfl⟩, hu⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers (p : B)) u
  choose u' hu using hu
  replace hu : ∀ i, algebraMap B U (u' i) = p ^ k * u i := fun i => (hu i).trans (by simp [Algebra.smul_def])
  have core : ∀ (S : Type) [CommRing S] (x : B →+* S) (z : U →+* S) (ψ : R' →+* S), (∀ b, z (algebraMap B U b) = x b) →
      (∀ l, z (η (G l)) = z (η (G (W.i δ'.j))) * ψ (δ'.φ (dualInProof_2 A _ l))) → (∀ c, x (ι (ι₀ (δ.φ (codRestrictDual A _ c)))) = ψ (δ'.φ (codRestrictDual A _ c))) →
      ∃ β : Y →+* S, β.comp lam = z.comp η ∧ β.comp φ' = ψ.comp δ'.φ ∧ ∑ i, x (u' i) • (o i).map ψ =
        (p : S) ^ k • (δ'.g.map ψ * c.map β * (δ.g.map ((x.comp ι).comp ι₀))⁻¹) := fun S _ x z ψ hz h1 h2 => by
    obtain ⟨Λ, rfl, rfl⟩ := un S z ψ (RingHom.ext_int _ _)
    obtain rfl : (Λ.comp i₁).comp (algebraMap B U) = x := RingHom.ext hz
    obtain ⟨β, b1Impl, b2Impl, b3Impl⟩ := hm _ Λ h1 fun c => (congrArg (Λ.comp i₁) (sq _)).trans (h2 c)
    refine ⟨β, b1Impl, b2Impl, ?_⟩
    have := congrArg (·.map Λ) eq
    simp only [Matrix.map_mul] at this
    rw [b3Impl, ← evalIff_3 _ δ.iso.1.1]
    exact Eq.trans (Matrix.ext fun _ _ => by simp [Matrix.sum_apply, hu, Finset.mul_sum, mul_assoc]) (congrArg _ this.symm)
  refine ⟨k, n, u', fun i => (o i).map ι₁, ⟨fun _ _ _ => subringClosure_4 A hf _, fun j => (hb.t j).1 ▸ subringClosure_4 A hf _⟩, ?_, ?_⟩
  · rintro x ψ y β E E' ⟨-, hβ, z, hz, ev⟩ on hcovInProof
    have p1 := finrankBoundSubring_2 hs on
    have p2 := finrankBoundSubring_2 hb hcovInProof
    obtain ⟨c₀, c1, c2⟩ := (A.hk _ _ _ _ (t _ hβ).1).2 y p1.zModIff p1.le p2.le
    obtain ⟨γ, b1Impl, -, b3Impl⟩ := core ℂ (comapIffValuation_3 v x) z (comapIffValuation_3 v (ψ.comp ι₁)) hz (fun l => (ev _).toPIdentity (mulEqEval_3 (j' := δ'.j) A t T ⟨β, hβ⟩ l ▸
      (ev _).mul ((A.pull _ _ (t _ hβ).1 y p1.zModIff _ _).2 (p2 _)))) fun c => (toPIdentityLamBoundEq A hs on c).trans (toPIdentityLamBoundEq A hb hcovInProof c).symm
    obtain rfl : c.map γ = c₀ := Matrix.ext fun a b => h.ev y ⟨β, hβ⟩ γ a b _ (fun q => (RingHom.congr_fun b1Impl q : γ _ = z _) ▸ ev q) (c1 a b)
    rw [show Matrix.map _ (fun z : v.V => (z : ℂ)) = _ from Eq.trans (Matrix.ext fun _ _ => by simp [Matrix.sum_apply]) b3Impl,
      ((hs.on _ _ _).1 on).2, ((hb.on _ _ _).1 hcovInProof).2, Matrix.mul_assoc, c2, Matrix.smul_mul, Matrix.mul_assoc (_ * _), Matrix.mul_assoc]
    congr 3
    exact (nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (mapMatrixMulIdentity δ.iso.1 (comapIffValuation_3 v ((x.comp ι).comp ι₀))).1)).symm
  rintro S _ x ψ coeffIffRange hh hx _ rfl
  let F := algebraMap S (Localization.Away (p : S))
  obtain ⟨z, hz⟩ := natDegreeEqQ U (F.comp x) (map_natCast F p ▸ IsLocalization.Away.algebraMap_isUnit _)
  have g1 : ∀ l, z (η (G l)) = z (η (G i)) * F.comp ψ (f l) := fun l => (isUnitInProof.map z).mul_left_cancel (by
    rw [← mul_assoc, ← map_mul, ← map_mul, ← hg, ← hg, hz, hz]; exact (congrArg F (hx l)).trans (map_mul F _ _))
  obtain ⟨γ, b1Impl, b2Impl, b3Impl⟩ := core _ _ z ((F.comp ψ).comp ι₁) hz (fun l => by
      rw [g1 l, g1 (W.i _), RingHom.comp_apply _ ι₁, ← hf, mul_assoc, ← map_mul, mul_left_comm, isForm_6 A hf, mul_one])
    fun c => congrArg F (sub_eq_zero.1 (isHausdorff hh fun k => let ⟨z, u⟩ := oMembership_6 hp.out.ne_zero V.pr.2.2.2 (c : K).2 (isIntegrallyClosedIsIntegralIffMem c) k
      sub_sub_sub_cancel_right _ _ (z : S) ▸ dvd_sub (powDvdSub_10 A V sat hs u (x.comp ι)) (powDvdSub_10 A V sat hb u ψ)))
  have b0Impl : γ.comp (lam.comp (μ.comp (inclusion le_sup_left))) = (((F.comp x).comp ι).comp ι₀).comp δ.φ := RingHom.ext fun r =>
    (RingHom.congr_fun b1Impl _).trans ((congrArg z (sq r)).trans (hz _))
  obtain ⟨m1, prodEqMul, maxLeMaxRightMap⟩ := IntegralLieConnections.P.nonsingInvMulCancelRightIsUnitIff s _ _ _ _ _ _ _ _ d c γ _ _ (subfieldInProof_18 (A.etaleLam _).2.2.1 (γ.comp φ')) h.mor (b0Impl ▸ mapMatrixMulIdentity δ.iso.1 _)
    (b2Impl ▸ mapMatrixMulIdentity δ'.iso.1 _)
  obtain ⟨k1Impl, k2Impl, k3⟩ := pNeNatDegree_2 (f := F) (c := ∑ i, x (u' i) • ((o i).map ι₁).map ψ) (k := (p : S) ^ k) (IsLocalization.injective _
    (Submonoid.powers_le.2 coeffIffRange.mem_nonZeroDivisors)) (Eq.trans (Matrix.ext fun _ _ => by simp [Matrix.sum_apply])
      (b3Impl.trans (by rw [map_pow, map_natCast])))
  refine ⟨k1Impl m1, k2Impl prodEqMul, fun d₀ => ?_⟩
  obtain ⟨d', r⟩ := algebraMapIdentity_120 (R := Localization.Away (p : S)) d₀ p
  refine k3 d₀ d' _ _ r (by simp) ?_
  convert maxLeMaxRightMap d' _ _ (b0Impl ▸ sumGt_5 δ.grImpl.1 hs.t a.dt _ d') (b2Impl ▸ sumGt_5 δ'.grImpl.1 hb.t b.dt _ d') fun q => sub_eq_zero.1
    (h.aevalEqPolynomial _ _ _ (subIdentity_98 d' γ (.id _) _ d) (fun j => ?_) q) using 3
  · congr 1; ext; simp [F, r, Algebra.smul_def]
  · ext; simp [F, r, Algebra.smul_def]
  have := fun i => (h.mor.ext i).1 ((W.P δ.j).t j)
  simp only [RingHom.comp_apply, ((A.etaleLam _).2.1.dt _ _).1] at this
  simp [this, apply_ite]
omit T sq hg V hs t isUnitInProof hp
theorem htFinrankBound (hkbImpl : SubMembershipExpSymCondition) (matrixEqExp : PtsCardCarrierCondition) (reg : IsOfFinAddOrderLinearIndependent) (commuteIff : SubmoduleMatrixSubringCondition) (algebraizeAlgebraMap : RangeEtaleCondition) (etaleLamMvPolynomial : CharZeroSubringCondition) (pt : SubmoduleCondition_6) (tendstoGtCompletion : AddSubmonoidProjCondition) (etaleLamSingleMembership : IsDomainLocalizationCondition) (powBoundInProof_141 : SubringValuationSubringCondition) : derivativeEqSubmodule := by
  refine fun D C s K W l H N A p hp v V Y o m e₀ prodEqZero => ⟨W.k, fun M e 𝓗 t a ⟨R, _, δ, ι₀, hs⟩ i f cf => ?_⟩
  obtain ⟨Q, μ, G, T⟩ := logBound_4 (j := δ.j) A t V hkbImpl matrixEqExp reg commuteIff algebraizeAlgebraMap etaleLamMvPolynomial pt
  obtain ⟨-, -, s3Impl, κ, s4Impl, cardGt⟩ := sat _ _ _ _ W _ H N A p v V M R δ a ι₀ hs
  have hf := (s3Impl (dualInProof_2 A _) fun _ => rfl).2 i f cf
  obtain ⟨U, _, ρ, η, sq, top, u1, primrecGtUnpair, un, -⟩ := algebraizeAlgebraMap _ _ _ κ μ
  obtain ⟨-, _, bjImpl, ⟨ε, eeImpl, -⟩, -⟩ := (tendstoGtCompletion p _ R _ hp.out δ.grImpl).2 _ ι₀ hs.cp
  obtain ⟨B, ι, b1Impl, b2Impl, b3Impl, b4Impl, _⟩ := etaleLamSingleMembership p a.R U ρ a.aevalMemSubmodule_2 (have := δ.grImpl.2.2; (RingEquiv.ofBijective _ bjImpl).symm.toMulEquiv.isDomain _)
    (letI := ε.toAlgebra; haveI : Algebra.FiniteType _ _ := finiteTypeInProof_4 eeImpl; Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin s.m) (ZMod p)) _)
    (u1 T.etaleLam.1) (primrecGtUnpair T.etaleLam.2)
  replace b1Impl : ∀ r, algebraMap B U (ι r) = ρ (algebraMap _ _ r) := RingHom.congr_fun b1Impl
  have sq' : ∀ r, η (μ (inclusion le_sup_left r)) = algebraMap B U (ι (ι₀ (δ.φ r))) := fun r =>
    (RingHom.congr_fun sq _).symm.trans ((congrArg ρ (RingHom.congr_fun s4Impl r)).trans (b1Impl _).symm)
  obtain ⟨⟨_, k, rfl⟩, hg⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers (p : B)) fun l => ι (f (W.i δ.j)) • η (G l)
  choose g hg using hg
  replace hg : ∀ l, algebraMap B U (g l) = algebraMap B U (p ^ k * ι (f (W.i δ.j))) * η (G l) := fun l =>
    (hg l).trans ((smul_smul _ _ _).trans (Algebra.smul_def _ _))
  have subalgebraUnits := IsLocalization.Away.algebraMap_isUnit (S := U) (p : B)
  have isUnitInProof : IsUnit (algebraMap B U (p ^ k * ι (f (W.i δ.j)))) := by
    rw [map_mul, map_pow]; exact (subalgebraUnits.pow k).mul (((IsUnit.of_mul_eq_one _ (isForm_6 A hf)).map ι).map _)
  refine ⟨B, _, ι, subringInProof_3 ι η, k, g, ⟨b2Impl, isRegular_iff_mem_nonZeroDivisors.2 (mem_nonZeroDivisors_iff_right.2 fun r u =>
    Subtype.ext (subalgebraUnits.mul_left_eq_zero.1 (congrArg Subtype.val u))), b3Impl, b4Impl, fun x y E on β hβ => ?_, fun x y E on => ?_, ?_,
    existsSubtypeRingHom A V sat hs T sq' hg t isUnitInProof powBoundInProof_141⟩, dualSubring A T sq' hg prodEqZero hf, fun b ⟨R', _, δ', ι₁, hb⟩ i' f' cf' => expSym_18 A V sat hs T sq' hg t isUnitInProof algebraizeAlgebraMap hb
      (((sat _ _ _ _ W _ H N A p v V 3 R' δ' b ι₁ hb).2.2.1 (dualInProof_2 A _) fun _ => rfl).2 i' f' cf')⟩
  · have p1 := finrankBoundSubring_2 hs on
    obtain ⟨z₀, h0⟩ := natDegreeEqQ (p := p) (Localization.Away (p : a.R)) (comapIffValuation_3 v x) inrGtEqMatrix
    have p2 := cardGt x y E z₀ on (RingHom.ext h0)
    let χ : Q →+* W.L y := ((Pi.evalRingHom _ (⟨_, hβ⟩ : 𝓗)).comp Q.subtype).codRestrict _ fun q => (T.pt y p1.zModIff p1.le).1 q _
    obtain ⟨z, z1Impl, z2Impl⟩ := un _ z₀ ((W.ev y).comp χ) (RingHom.ext fun r => (p2 r).toPIdentity
      ((congrArg (W.subringInProof_10 y · _) (T.mu r ⟨_, hβ⟩)).mp (polynomialIdentityEqResidue_2 p1.zModIff (χ (μ r)))))
    have powMemAddSubmonoid : ∀ r, z (algebraMap B U (ι r)) = x r := fun r => (congrArg z (b1Impl r)).trans ((RingHom.congr_fun z1Impl _).trans (h0 r))
    have lieLeNorm : ∀ b, z.comp (algebraMap B U) b ∈ v.V := fun b => by
      letI := ι.toAlgebra
      obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.map_of_comp_eq x (z.comp (algebraMap B U)) (RingHom.ext powMemAddSubmonoid).symm
        (b2Impl.to_isIntegral b))
      exact e ▸ w.2
    have e : (RingHom.codRestrict _ _ lieLeNorm).comp ι = x := RingHom.ext fun r => Subtype.ext (powMemAddSubmonoid r)
    have ev : ∀ q : Q, W.subringInProof_10 y (q.1 ⟨β, hβ⟩) (z (η q)) := fun q => ⟨p1.zModIff, _, (RingHom.congr_fun z2Impl q).symm⟩
    refine ⟨_, ⟨e, ⟨E, e.symm ▸ on⟩, hβ, z, fun _ => rfl, ev⟩, fun x' ⟨e', _, _, z', h', evalEqZero_5⟩ => RingHom.ext fun b => Subtype.ext
      ((h' b).symm.trans (top.ge.trans (sup_le (c := z'.eqLocus z) ?_ ?_) trivial))⟩
    · rintro _ ⟨r, rfl⟩
      exact RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (p : a.R)) (j := z'.comp ρ) (k := z.comp ρ) (RingHom.ext fun r =>
        ((congrArg z' (b1Impl r)).symm.trans ((h' _).trans (congrArg _ (RingHom.congr_fun e' r)))).trans ((powMemAddSubmonoid r).symm.trans (congrArg z (b1Impl r))))) r
    rintro _ ⟨q, rfl⟩
    exact (evalEqZero_5 q).toPIdentity (ev q)
  · have p1 := finrankBoundSubring_2 hs on
    obtain ⟨z, hz⟩ := natDegreeEqQ (p := p) U (comapIffValuation_3 v x) inrGtEqMatrix
    obtain ⟨β, h⟩ := (T.pt y p1.zModIff p1.le).2 (z.comp η) (by
      rw [RingHom.comp_assoc, ← sq]; exact cardGt _ y E (z.comp ρ) on (RingHom.ext fun r => (congrArg z (b1Impl r)).symm.trans (hz _)))
    refine ⟨β, β.2, fun β' => ⟨fun ⟨_, b, z', h', ev⟩ => (h ⟨β', b⟩).1 ?_, fun ⟨γ, c, e⟩ =>
      ⟨⟨E, on⟩, e ▸ mulMembership_44 A t β c, z, hz, (h ⟨β', _⟩).2 ⟨γ, c, e⟩⟩⟩⟩
    rwa [IsLocalization.ringHom_ext (.powers (p : B)) (j := z) (k := z') (RingHom.ext fun r => (hz r).trans (h' r).symm)]
  rintro x y β ⟨⟨E, on⟩, hβ, z, hz, ev⟩ l
  have p1 := finrankBoundSubring_2 hs on
  have n := A.intermediateFieldNeZero_5 p1.zModIff p1.le
  obtain ⟨j0Impl, v1⟩ := (A.val _ _ (t _ hβ).1 (W.i δ.j) l).2 y p1.zModIff
  obtain ⟨⟨-, n', -⟩, v2⟩ := cf _ y E on
  rw [← hz, hg, map_mul, hz, (ev _).toPIdentity (T.g l ⟨β, hβ⟩ ▸ (v1 n).1 :), map_mul, MulMemClass.coe_mul, show (x (ι _) : ℂ) = _ from v2 _]
  simp; field_simp

end PureShimura.IntegralAffineCharts.hMap_20
