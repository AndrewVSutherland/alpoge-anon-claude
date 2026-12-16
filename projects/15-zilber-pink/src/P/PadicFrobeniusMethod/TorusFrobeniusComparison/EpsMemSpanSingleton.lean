import P.PadicFrobeniusMethod.PadicCompleteAlgebras.CompAssocG
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPolynomialPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.EpsPadTheory
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices IsLocalRing
open Ideal (span mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Lie (IsUnitCondition)
variable {p m : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {U V : PadEtaleLamMvPolynomialMvPowerData p W m}

section
variable (U) (𝒪 : Set (U.S →+* W))
def AevalNormCondition (f : U.S) : Prop := ∀ z ∈ U.mvPowerSeries_2, z ∈ 𝒪 → (p : W) ∣ z f
def submoduleResidueField (z : U.S →+* W) : Prop := ∀ f, AevalNormCondition U 𝒪 f → (p : W) ∣ z f
def subInProof_13 (z : U.S →+* W) : Prop := ∃ h, ¬ (p : W) ∣ z h ∧ ∀ f, AevalNormCondition U 𝒪 f → (p : U.S) ∣ h * f
variable {U 𝒪} {𝒪' : Set (U.S →+* W)} {z : U.S →+* W}
theorem degreeOfEqMinpoly (q : (idealValuationSubring p A).IsPrime) {a b : A} (h : (p : A) ∣ a * b) (k : ¬ (p : A) ∣ a) : (p : A) ∣ b :=
  mem_span_singleton.1 ((q.mem_or_mem (mem_span_singleton.2 h)).resolve_left (mt mem_span_singleton.1 k))
theorem submoduleResidueField.ex (c : submoduleResidueField U 𝒪 z) {h} (k : ¬ (p : W) ∣ z h) : ∃ y ∈ U.mvPowerSeries_2, y ∈ 𝒪 ∧ ¬ (p : W) ∣ y h :=
  by_contra fun n => k (c h fun y s o => by_contra fun u => n ⟨y, s, o, u⟩)
theorem submoduleResidueField.cellLeExp (c : submoduleResidueField U 𝒪 z) : subInProof_13 U 𝒪' z → ∃ y ∈ U.mvPowerSeries_2, y ∈ 𝒪 ∧ subInProof_13 U 𝒪' y := fun ⟨h, a, b⟩ =>
  let ⟨y, s, o, u⟩ := c.ex a; ⟨y, s, o, h, u, b⟩
variable (w : valuationSubringInProof_5 p W)
include w
theorem subInProof_13.isAlgClosedIsLocalRing : subInProof_13 U 𝒪 z → submoduleResidueField U 𝒪 z := fun ⟨_, a, b⟩ f v => degreeOfEqMinpoly w.2.2.1.isPrime (map_mul z _ f ▸ mapDvdIsSaturatedDvd z (b f v)) a
variable (mvPolynomialSubring : ProdSymCondition)
include mvPolynomialSubring
theorem co (z : U.S →+* W) : ∃ ε, ∃ P : Ideal U.S, ¬ (p : W) ∣ z ε ∧ P.IsPrime ∧ ∀ f, f ∈ P ↔ (p : U.S) ∣ ε * f := by
  obtain ⟨-, -, -, -, -, n, ε, o, q⟩ := mvPolynomialSubring p W m U w
  obtain ⟨i, hi⟩ : ∃ i, z (ε i) ∉ idealValuationSubring p W := not_forall.1 fun h => w.2.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (by
    rw [← map_one z, ← o.complete, map_sum]; exact sum_mem fun i _ => h i))
  exact ⟨ε i, _, mt mem_span_singleton.2 hi, q i, fun f => Ideal.mem_span_pair.trans ⟨fun ⟨a, b, e⟩ =>
    ⟨ε i * a, by linear_combination (-ε i) * e - b * (o.idem i).eq⟩, fun ⟨c, e⟩ => ⟨c, f, by linear_combination -e⟩⟩⟩
theorem submoduleResidueField.valuationLtOne_5 (c : submoduleResidueField U 𝒪' z) (k : ∀ y ∈ U.mvPowerSeries_2, y ∈ 𝒪' → subInProof_13 U 𝒪 y) : subInProof_13 U 𝒪 z := by
  obtain ⟨ε, P, a, q, e⟩ := co w mvPolynomialSubring z
  obtain ⟨y, s, o, u⟩ := c.ex a
  obtain ⟨h, b, d⟩ := k y s o
  exact ⟨ε, a, fun f v => (e f).1 ((q.mem_or_mem ((e _).2 ((d f v).mul_left ε))).resolve_left fun t =>
    b (degreeOfEqMinpoly w.2.2.1.isPrime (map_mul y ε h ▸ mapDvdIsSaturatedDvd y ((e h).1 t)) u))⟩
theorem fin {ι : Type} [Fintype ι] {𝒪 : ι → Set (U.S →+* W)} (d : U.MvPolynomialIsHomogeneousCondition_2 {y | ∃ i, y ∈ 𝒪 i}) (z : U.S →+* W) : ∃ i, subInProof_13 U (𝒪 i) z := by
  obtain ⟨ε, P, a, q, e⟩ := co w mvPolynomialSubring z
  by_contra n
  choose f v u using fun i => show ∃ f, AevalNormCondition U (𝒪 i) f ∧ f ∉ P from by_contra fun t =>
    n ⟨i, ε, a, fun f v => (e f).1 (by_contra fun s => t ⟨f, v, s⟩)⟩
  obtain ⟨i, -, h⟩ := Ideal.IsPrime.prod_mem_iff.1 ((e (∏ i, f i)).2 ((d _ fun y s ⟨i, o⟩ =>
    (v i y s o).trans (map_dvd y (Finset.dvd_prod_of_mem f (Finset.mem_univ i)))).mul_left ε))
  exact u i h
variable (zMod_11 : NontrivialIsSaturatedCondition) {π : U.S →+* V.S} (a : MvPolynomialIsHomogeneousCondition U V π) {y : V.S →+* W}
include zMod_11 a
theorem pull : subInProof_13 U 𝒪 (y.comp π) → subInProof_13 V {z | z.comp π ∈ 𝒪} y := fun ⟨h, b, c⟩ => ⟨π h, b, fun f v =>
  ((zMod_11 p W m U w).2 V π a).1 {z | z ∈ 𝒪 ∨ (p : W) ∣ z h} (fun g k => (mvPolynomialSubring p W m U w).2.2.2.1 g fun z s _ => by_contra fun n =>
    n (k z s (.inr (degreeOfEqMinpoly w.2.2.1.isPrime (by
      rw [← map_mul, mul_comm]; exact mapDvdIsSaturatedDvd z (c g fun z s o => k z s (.inl o))) n)))) _ fun z s o => by
    rw [map_mul]
    exact o.elim (fun o => (v z s o).mul_left _) fun o => o.mul_right _⟩
theorem push (d : V.TrdegOverCondition) {𝒬} (k : ∀ z ∈ V.mvPowerSeries_2, z ∈ 𝒬 → z.comp π ∈ 𝒪) : subInProof_13 V 𝒬 y → subInProof_13 U 𝒪 (y.comp π) := fun ⟨h, b, c⟩ => by
  obtain ⟨ε, P, u, q, e⟩ := co w mvPolynomialSubring (y.comp π)
  have i := (e p).2 (dvd_mul_left _ _)
  obtain ⟨Q, -, -, rfl⟩ := ((zMod_11 p W m U w).2 V π a).2.2.2 P _ q d i fun f t =>
    mem_span_singleton.2 (degreeOfEqMinpoly d (map_mul π ε f ▸ mapDvdIsSaturatedDvd π ((e f).1 t)) (mt (mapDvdIsSaturatedDvd y) u))
  exact ⟨ε, u, fun f v => (e f).1 (Q.mem_of_dvd (degreeOfEqMinpoly d (c (π f) fun z s o => v _ ((a.jjImpl z).trans s) (k z s o)) (mt (mapDvdIsSaturatedDvd y) b))
    (map_natCast π p ▸ i))⟩
end

section
variable (el : IdealIsAdicCompleteCondition) (eps : EtaleIsNoetherianRingCondition) [IsLocalRing A] (P : IsRegularIsAdicCompleteCondition p A)
include P
theorem pm : idealValuationSubring p A ≤ maximalIdeal A := haveI := P.2
  (IsAdicComplete.le_jacobson_bot _).trans (jacobson_eq_maximalIdeal ⊥ bot_ne_top).le
include el eps
theorem toPIdentity (hp : p.Prime) {η : R →+* S} (c : IsRegularIsAdicCompleteCondition p S) (t : EtaleIdealCondition p η) {x y : S →+* A} (e : x.comp η = y.comp η)
    (r : (residue A).comp x = (residue A).comp y) : x = y := by
  refine (el p R S A η hp c t _ P.2 (mem_span_singleton_self _) (y.comp η) ((mk _).comp y) rfl).unique ⟨RingHom.ext fun s => ?_, e⟩ ⟨rfl, rfl⟩
  obtain ⟨f, f1, f2⟩ := t
  obtain ⟨n, a, b, differentiableOnIdentity, h⟩ := eps _ _ f f1
  let q := fun x : S →+* A => Ideal.quotientMap (idealValuationSubring p A) x (PureShimura.FrobeniusLifts.atomBound x)
  let ρ : A ⧸ idealValuationSubring p A →+* ResidueField A := Ideal.Quotient.factor (pm P)
  have r' : ρ.comp (q y) = ρ.comp (q x) := Ideal.Quotient.ringHom_ext r.symm
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (∑ l, q x (a l) * q y (b l))
  have : IsUnit u := (residue_ne_zero_iff_isUnit u).1 (by
    have : ρ (mk _ u) = ρ.comp (q x) (∑ l, a l * b l) := by
      rw [hu, map_sum, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, map_mul, ← DFunLike.congr_fun r' (b l)]; rfl
    rw [differentiableOnIdentity, map_one] at this
    exact ne_of_eq_of_ne this one_ne_zero)
  exact sub_eq_zero.1 ((hu ▸ this.map (mk _)).mul_right_eq_zero.1 (h _ (q x) (q y) (Ideal.Quotient.ringHom_ext (by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, f2]; exact congrArg (mk _).comp e)) (mk _ s)))
theorem yIdentity_15 (w : valuationSubringInProof_5 p W) (mvPolynomialSubring : ProdSymCondition) {ι : W →+* A} (s : ∀ x, ∃ a, x - ι a ∈ maximalIdeal A) {y : U.S →+* A} (j : y.comp U.j = ι)
    {τ : Fin m → W} (t : ∀ i, y (U.t i) = ι (τ i)) : ∃ z ∈ U.mvPowerSeries_2, y = ι.comp z := by
  have j' : ∀ a, y (U.j a) = ι a := DFunLike.congr_fun j
  obtain ⟨x, x1, x2Impl⟩ := (mvPolynomialSubring p W m U w).2.2.1 _ (RingHom.ker_isMaximal_of_surjective ((residue A).comp y) fun c => by
    obtain ⟨c, rfl⟩ := residue_surjective c
    obtain ⟨a, h⟩ := s c
    exact ⟨U.j a, (congrArg (residue A) (j' a)).trans (Ideal.Quotient.eq.2 h).symm⟩)
  have powBoundInProof_2 : ∀ a, x (U.j a) = a := DFunLike.congr_fun x1
  have k : ∀ f a, residue A (y f) = residue A (ι a) ↔ mk (idealValuationSubring p W) (x f) = mk _ a := fun f a => by
    rw [Ideal.Quotient.eq, ← sub_eq_zero, ← map_sub, ← j', ← map_sub]
    simpa only [Ideal.mem_comap, map_sub x, powBoundInProof_2, RingHom.mem_ker, RingHom.comp_apply] using SetLike.ext_iff.1 x2Impl (f - U.j a)
  obtain ⟨z, ⟨z1Impl, z2Impl⟩, -⟩ := el p _ _ W _ w.1 U.pad U.etaleLam _ w.2.1.2 (mem_span_singleton_self _) (MvPolynomial.eval τ) ((mk _).comp x)
    (MvPolynomial.ringHom_ext (fun a => by simp [powBoundInProof_2]) fun i => by simpa using (k _ _).1 (congrArg _ (t i)))
  refine ⟨z, RingHom.ext fun a => by simpa using DFunLike.congr_fun z2Impl (.C a), toPIdentity el eps P w.1 U.pad U.etaleLam ?_
    (RingHom.ext fun f => (k f _).2 (DFunLike.congr_fun z1Impl f).symm)⟩
  rw [RingHom.comp_assoc, z2Impl]
  exact MvPolynomial.ringHom_ext (fun a => by simp [j']) fun i => by simp [t]
end

theorem int (hp : p.Prime) (r : IsRegular (p : A)) (q : (idealValuationSubring p A).IsPrime) {φ : A →+* A} (l : Lift p φ) (s k : ℕ) :
    ∀ y, (p : A) ^ k ∣ y - p ^ s * φ y → ∃ a : ℤ, (p : A) ^ k ∣ y - a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rintro y ⟨c, h⟩
    obtain ⟨a, ⟨x, u⟩, v⟩ : ∃ a : ℤ, (p : A) ∣ y - a ∧ (a : A) = p ^ s * a := by
      rcases s with _ | s
      · have := Fact.mk hp
        have : CharP (idealValuationSubring p A).ResidueField p := (CharP.charP_iff_prime_eq_zero hp).2 (by
          rw [← map_natCast (algebraMap A _), Ideal.algebraMap_residueField_eq_zero]; exact mem_span_singleton_self _)
        obtain ⟨a, e⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p (x := algebraMap A (idealValuationSubring p A).ResidueField y)).2 (by
          obtain ⟨d, t⟩ := mem_span_singleton.1 (l y)
          rw [← sub_eq_zero, ← map_pow, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
          exact mem_span_singleton.2 ⟨-d - p ^ k * c, by linear_combination -t - h⟩))
        exact ⟨a, mem_span_singleton.1 (Ideal.algebraMap_residueField_eq_zero.1 (by rw [map_sub, map_intCast, e, sub_self])), by simp⟩
      exact ⟨0, ⟨p ^ s * φ y + p ^ k * c, by push_cast; linear_combination h⟩, by simp⟩
    have u' := congrArg φ u
    rw [map_sub, map_intCast, map_mul, map_natCast] at u'
    obtain ⟨b, d, e⟩ := ih x ⟨c, r.1 (show (p : A) * _ = p * _ by linear_combination h - u + p ^ s * u' - v)⟩
    exact ⟨a + p * b, d, by push_cast; linear_combination u + p * e⟩

variable {n l k : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {g g' g'' f f' G G' ε : FlipCondition n A} {φ : A →+* A}
theorem spanIff_2 : affineHeightIdeal p k g g' ↔ (mk (span {(p : A) ^ k})).mapMatrix g = (mk (span {(p : A) ^ k})).mapMatrix g' :=
  ⟨fun h => Matrix.ext fun i j => Ideal.Quotient.eq.2 (h i j), fun h i j => Ideal.Quotient.eq.1 (congrFun₂ h i j)⟩
theorem spanIffG_2 (h : g = g') : affineHeightIdeal p k g g' := spanIff_2.2 (congrArg _ h)
theorem spanIffG (h : affineHeightIdeal p k g g') : affineHeightIdeal p k g' g := spanIff_2.2 (spanIff_2.1 h).symm
theorem gInProof_2 (h : affineHeightIdeal p k g g') (h' : affineHeightIdeal p k g' g'') : affineHeightIdeal p k g g'' := spanIff_2.2 ((spanIff_2.1 h).trans (spanIff_2.1 h'))
theorem spanIffMapMul_2 (f) (h : affineHeightIdeal p k g g') : affineHeightIdeal p k (f * g) (f * g') := spanIff_2.2 (by rw [map_mul, map_mul, spanIff_2.1 h])
theorem spanIffMapMul (f) (h : affineHeightIdeal p k g g') : affineHeightIdeal p k (g * f) (g' * f) := spanIff_2.2 (by rw [map_mul, map_mul, spanIff_2.1 h])
theorem sumIdentity_24 (z : A →+* B) (h : affineHeightIdeal p k g g') : affineHeightIdeal p k (g.map z) (g'.map z) := fun i j =>
  mem_span_singleton.2 ((powerSeriesIff z (mem_span_singleton.1 (h i j))).trans (map_sub z (g i j) (g' i j)).dvd)
theorem inrEqPow (a : DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) g) {i j} (z : g i j ≠ 0) : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ :=
  sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (a.2 i j z).2)
theorem subalgebraEvalGt_3 (a : DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) g) : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g := fun _ _ h => by_contra fun z => h.ne (inrEqPow a z)
theorem derivationSubmoduleIdentity_8 (a : DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) g) : derivationSubmodule p H μ A * g = g * derivationSubmodule p H μ A := Matrix.ext fun i j => by
  rw [derivationSubmodule, mul_diagonal, diagonal_mul]
  by_cases z : g i j = 0
  · simp [z]
  rw [inrEqPow a z, mul_comm]
theorem diagonalDerivationSubmoduleMap : InjInjectivePadicValNatData p H μ k G → AddSubgroupMonoEqZeroOfNegEqZeroOf H μ G := fun ⟨_, a, _, e⟩ => e ▸ mulEqSubmodule (diagonalInProof _) (subalgebraEvalGt_3 a)
theorem derivationSubmodule_2 : InjInjectivePadicValNatData p H μ k (derivationSubmodule p H μ A) := ⟨1, isUnitOneDiagonal, spanIffG_2 rfl, (mul_one _).symm⟩
theorem aevalIdentitySumIdentityMap (z : A →+* B) : InjInjectivePadicValNatData p H μ k G → InjInjectivePadicValNatData p H μ k (G.map z) := fun ⟨_, a, c, e⟩ =>
  ⟨_, aevalIdentity_7 a z, gInProof_2 (sumIdentity_24 z c) (spanIffG_2 (map_one z.mapMatrix)), by rw [e, Matrix.map_mul, derivationSubmoduleIdentity]⟩
theorem mulOneMulNonsingInvMap (a : DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) g) : InjInjectivePadicValNatData p H μ k G → InjInjectivePadicValNatData p H μ k (g * G * g⁻¹) := fun ⟨_, b, c, e⟩ =>
  ⟨_, addMemIsUnitNonsingInvIff (addMemIsUnitNonsingInvIff a b) (isAlgebraicValuation a), gInProof_2 (spanIffMapMul _ (spanIffMapMul_2 _ c)) (spanIffG_2 (by rw [mul_one, mul_nonsing_inv _ (analyticAtGtDet a)])), by
    simp only [e, ← mul_assoc, derivationSubmoduleIdentity_8 a]⟩
theorem mvPolynomialEq (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (a : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ f) : f * derivationSubmodule p H μ A = derivationSubmodule p H μ A * mvPolynomialPolynomial_2 p H μ f := Matrix.ext fun i j => by
  rw [derivationSubmodule, mul_diagonal, diagonal_mul, mvPolynomialPolynomial_2, of_apply]
  by_cases c : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ
  · simp [a i j c]
  have := abs_le.1 (w i); have := abs_le.1 (w j)
  rw [mul_comm, ← mul_assoc, ← pow_add]
  congr 2; omega
def idealEqTop (A : Type) [CommRing A] (x : FlipCondition n (ZMod (p ^ k))) : FlipCondition n A := x.map fun c => ((c.cast : ℤ) : A)
theorem matrixMapIntCastEq (z : A →+* B) (x : FlipCondition n (ZMod (p ^ k))) : (idealEqTop A x).map z = idealEqTop B x := Matrix.ext fun _ _ => map_intCast z _
variable (hp : p.Prime) (P : IsRegularIsAdicCompleteCondition p A) (natDegreeEqQ : Lift p φ)
include hp P natDegreeEqQ
theorem distIdentity_6 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (q : (idealValuationSubring p A).IsPrime) (s : InjInjectivePadicValNatData p H μ k G) (s' : InjInjectivePadicValNatData p H μ k G') (a : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ f)
    (c : CommuteIsHomogeneousCondition φ G G' f) : ∃ x : FlipCondition n (ZMod (p ^ k)), affineHeightIdeal p k f (idealEqTop A x) := by
  obtain ⟨u, -, u1, rfl⟩ := s
  obtain ⟨v, -, v1, rfl⟩ := s'
  rw [CommuteIsHomogeneousCondition, ← mul_assoc, mvPolynomialEq w (kerRange a φ), mul_assoc, mul_assoc] at c
  have := gInProof_2 (gInProof_2 (spanIffG (spanIffMapMul f v1)) (spanIffG_2 (gIdentity_3 P.1 c))) (spanIffMapMul_2 _ u1)
  rw [one_mul, mul_one] at this
  choose x h using fun i j => int hp P.1 q natDegreeEqQ _ k _ (mem_span_singleton.1 (this i j))
  refine ⟨of fun i j => x i j, fun i j => mem_span_singleton.2 ?_⟩
  have := map_dvd (Int.castRingHom A) ((ZMod.intCast_zmod_eq_zero_iff_dvd (x i j - ZMod.cast (x i j : ZMod (p ^ k))) (p ^ k)).1 (by simp))
  simp only [Nat.cast_pow, map_pow, map_natCast, map_sub, eq_intCast] at this
  exact (dvd_add (h i j) this).trans (sub_add_sub_cancel _ _ _).dvd
variable (o : p ≠ 2) {a : HasDerivAtCondition n m R} (ok : a.SubringLamCondition p H μ ⊤) {σ : W →+* W}
include o ok
omit natDegreeEqQ
theorem gIdentity_51 {x} : repEqZero p H a φ x G → repEqZero p H a φ x G' → G = G' := fun ⟨_, t, e⟩ ⟨_, t', e'⟩ => by
  rw [e, e', ((PureShimura.FrobeniusLifts.valuationBound_17 ok).existsValuationBoundX hp (PureShimura.FrobeniusLifts.spanInProof_2 hp o P) t.1).unique t t']
theorem isUnitInProof_15 {x} (h : repEqZero p H a φ x G) (u : IsUnit (coeffEqSum H μ G)) : IsUnit (coeffEqSum H μ (a.G.map x)) := by
  obtain ⟨Y, t, rfl⟩ := h
  have c : affineHeightIdeal p 1 Y 1 := fun i j => mem_span_singleton.2
    ((pow_one (p : A)).symm ▸ ((PureShimura.FrobeniusLifts.valuationBound_17 ok).subalgebraIdeal hp (PureShimura.FrobeniusLifts.spanInProof_2 hp o P) t.1 t).2 i j)
  refine isUnitInProof_2 P.2 u (pow_one (p : A) ▸ mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_))
  rw [← mapDetIsRegularEq, ← mapDetIsRegularEq]
  exact congrArg _ (spanIff_2.1 (gInProof_2 (spanIffG_2 (one_mul _).symm) (spanIffMapMul _ (spanIffG c))))
theorem gIdentity_9 (I : subringInProof_21 p H μ σ k a U) {z : U.S →+* A} (h : repEqZero p H a φ (z.comp I.x) G) (e : z.comp I.c.φ = φ.comp z) :
    CommuteIsHomogeneousCondition φ G (I.c.G.map z) (I.e.map z) :=
  let ⟨_, b, c⟩ := I.fr.2.2.2
  gIdentity_51 hp P o ok (ringHomCompAssoc b e) h ▸ matrixMapMul c e

end PureShimura.PadicEtaleCharts.EpsPadTheory
