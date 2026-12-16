import P.PadicFrobeniusMethod.FrobeniusLiftConnections.SubmoduleSubmonoidEnd
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SelAddBound
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MonotoneMapIsLocalHom

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.submoduleInProof_18
open Matrix FrobeniusMatrices IsLocalRing
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
section
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l}
variable (H) in
structure matrixInProof_61 (c : ℕ) : Prop where
  two : ∀ {R : Type} [CommRing R], IsUnit (c.factorial : R) → IsUnit (2 : R)
  aut : ∀ {R : Type} [CommRing R] {Λ} {g : FlipCondition n R}, IsUnit (c.factorial : R) → g ∈ ChevalleyGroups.G H Λ ⊤ → DerivationSubmoduleDiagonalCondition H Λ g ∧ g⁻¹ ∈ ChevalleyGroups.G H Λ ⊤
  isOpenMemTarget : ∀ {R : Type} [CommRing R] [IsLocalRing R] {Λ} {g : FlipCondition n R}, IsUnit (c.factorial : R) → DerivationSubmoduleDiagonalCondition H Λ g →
    ChevalleyGroups.ForAllDataStdCondition (maximalIdeal R) g 1 → g ∈ ChevalleyGroups.G H Λ ⊤
  desc : ∀ {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] (τ : R →+* S) {g : FlipCondition n R},
    IsUnit (c.factorial : R) → DerivationSubmoduleDiagonalCondition H ⊤ g → g.map τ ∈ ChevalleyGroups.G H ⊤ ⊤ → g ∈ ChevalleyGroups.G H ⊤ ⊤
theorem matrixValuationSubring (auImpl : ChevalleyGroups.SubfieldCountableCondition) (σ : ChevalleyGroups.Std H) : ∃ c, matrixInProof_61 H c := by
  obtain ⟨c, -, h⟩ := σ.existsIsUnitFactorial
  obtain ⟨c', -, h'⟩ := auImpl n l H σ
  obtain ⟨𝒟, -, h'⟩ := h' ⊤
  replace h := h (c + c') (by omega)
  have primeInProof : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → IsUnit (c'.factorial : R) := fun u =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) u
  have ok : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → ChevalleyGroups.SubringLamCondition c' (⊤ : Subring R) := fun u =>
    (primeInProof u).exists_left_inv.imp fun _ b => ⟨trivial, b⟩
  have a1 : ∀ {R : Type} [CommRing R] {Λ} {g : FlipCondition n R}, IsUnit ((c + c').factorial : R) → g ∈ ChevalleyGroups.G H Λ ⊤ →
      DerivationSubmoduleDiagonalCondition H Λ g ∧ g⁻¹ ∈ ChevalleyGroups.G H Λ ⊤ := fun u m => ⟨⟨(h _ u).1.lieInProof_4 m, fun i j z => by_contra fun k => z (ChevalleyGroups.Decompositions.gMemSubmodule m i j k)⟩,
    ((h _ u).1.mulEqOne m).elim fun _ k => inv_eq_right_inv k.2.1 ▸ k.1⟩
  refine ⟨c + c', fun u => (h _ u).1.two, a1, fun {R _ _ Λ g} u a m => (h _ u).1.lift (h _ u).2 (residue R) residue_surjective a.1.2
    (mul_nonsing_inv _ (analyticAtGtDet a)) (fun i j k => by_contra fun z => k (a.2 i j z)) (fun i j k => by_contra fun z => k ((isAlgebraicValuation a).2 i j z))
    (Set.mem_of_eq_of_mem ((Matrix.ext fun i j => Ideal.Quotient.eq.2 (m i j)).trans (map_one (residue R).mapMatrix)) (one_mem _)),
    fun {R S _ _ _ _} τ g u a m => ?_⟩
  have u' : IsUnit ((c + c').factorial : S) := map_natCast τ _ ▸ u.map τ
  have t := (h _ u).1.two
  have q := h' R (ok u)
  have q' := (h' S (ok u') _).1 (aevalIdentity_7 a τ).1
  rw [ChevalleyGroups.valuationIdentityIdentity_5 (h _ u').1.two] at q'
  rw [ChevalleyGroups.valuationIdentityIdentity_5 t] at q
  obtain ⟨δ, ⟨d1, k, k1Impl, k2Impl⟩, -⟩ := (q g).1 a.1
  obtain ⟨δ', ⟨d2, k', k3, k4⟩, -⟩ := (q 1).1 (isUnitOneDiagonal (Λ := ⊤)).1
  have mp : ∀ {δ : FlipCondition n ℤ} {g k : FlipCondition n R}, (c'.factorial : R) • g = δ.map Int.cast * k →
      (c'.factorial : S) • τ.mapMatrix g = δ.map Int.cast * τ.mapMatrix k := fun e => by
    have := congrArg τ.mapMatrix e
    rw [map_mul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S] at this
    exact this.trans (congrArg (· * _) (Matrix.ext fun _ _ => map_intCast τ _))
  obtain rfl := q'.unique ⟨d1, _, ChevalleyGroups.mapMatrixMemTop τ t k1Impl, mp k2Impl⟩ ⟨d2, _, mul_mem (ChevalleyGroups.mapMatrixMemTop τ t k3) m, by
    rw [← mul_assoc, ← mp k4, map_one, smul_mul_assoc, one_mul]⟩
  rw [show g = k'⁻¹ * k from gIdentity_2 (primeInProof u).isRegular (by
    rw [k2Impl, ← one_mul (k'⁻¹ * k), ← smul_mul_assoc, k4, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet (a1 u k3).1)])]
  exact mul_mem (a1 u k3).2 k1Impl
theorem isUnitFactorial_4 {A : Type} [CommRing A] {p c : ℕ} (hp : p.Prime) (l : c < p) (h : IsRegularIsAdicCompleteCondition p A) : IsUnit (c.factorial : A) := by
  obtain ⟨s, t, st⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_factorial_of_lt l)).intCast (R := A)
  rw [Int.cast_natCast, Int.cast_natCast] at st
  exact isUnit_of_mul_isUnit_right (matrixBound_22 h.2 (z := t * _) (by
    rw [← st, sub_add_cancel_right]; exact neg_mem (Ideal.mul_mem_left _ s (Ideal.mem_span_singleton_self _))))
end

variable {p m m' : ℕ} {e : Loc p} {Λ : ChevalleyGroups.LtImpl e.l} {R R' : Type} [CommRing R] [CommRing R'] {a : HasDerivAtCondition e.s.N m R} {b : HasDerivAtCondition e.s.N m' R'}
  {x x' x'' : R →+* e.w.V} {Y Y' : FlipCondition e.s.N e.w.V} {π s t : e.w.V} {I : Ideal e.w.V} {η : R' →+* R} {Γ : FlipCondition e.s.N R}
theorem valuationEqOne_9 (s : e.w.V) : e.v.ν s ≤ 1 := (e.valuationLePow_2 _).1 s.2
theorem rootsIffNatDegree : s ∣ t ↔ e.v.ν t ≤ e.v.ν s := ⟨fun ⟨u, h⟩ => h ▸ (map_mul e.v.ν s.1 u).trans_le
  (mul_le_of_le_one_right (e.v.ν.nonneg _) (valuationEqOne_9 u)), fun h => by
    obtain z | z := eq_or_ne s.1 0
    · rw [z, map_zero, e.v.ν.nonpos_iff] at h
      exact (show t = 0 from Subtype.ext h) ▸ dvd_zero s
    · exact ⟨⟨t / s, (e.valuationLePow_2 _).2 (map_div₀ e.v.ν _ _ ▸ div_le_one_of_le₀ h (e.v.ν.nonneg _))⟩,
        Subtype.ext (mul_div_cancel₀ _ z).symm⟩⟩
theorem valuationBound_14 (h : e.v.ν s < 1) (z : t ≠ 0) : ∃ k, Ideal.span {s} ^ k ≤ Ideal.span {t} :=
  (exists_pow_lt_of_lt_one (e.v.ν.pos fun u => z (Subtype.ext u)) h).imp fun k u => by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton, rootsIffNatDegree]
    exact (map_pow e.v.ν s.1 k).trans_le u.le
theorem valuationBound {ι : Type} [Finite ι] (s : e.w.V) (f : ι → e.w.V) : ∃ π, (π = s ∨ ∃ i, π = f i) ∧ π ∣ s ∧ ∀ i, π ∣ f i := by
  obtain ⟨o, h⟩ := Finite.exists_max fun o : Option ι => e.v.ν (o.elim s f : e.w.V)
  exact ⟨o.elim s f, o.casesOn (.inl rfl) fun i => .inr ⟨i, rfl⟩, rootsIffNatDegree.2 (h none), fun i => rootsIffNatDegree.2 (h (some i))⟩
include e in
theorem valuationEqOne_3 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast e.v.hp.1.one_lt)
theorem valuationLePow_4 : e.v.ν (p : e.w.V) = (p : ℝ)⁻¹ := e.v.hp.2
theorem valuationBound_7 : (p : e.w.V) ≠ 0 := fun h => e.v.hp.1.ne_zero (by exact_mod_cast h)
variable (e) in
def subringInProof_5 (π : e.w.V) : Prop := e.v.ν π.1 ^ (p - 1) < (p : ℝ)⁻¹
theorem subringInProof_5.valuationStrictBound_2 (h : subringInProof_5 e π) : e.v.ν π < 1 := not_le.1 fun u => (h.trans (valuationEqOne_3 (e := e))).not_ge (one_le_pow₀ u)
theorem subringInProof_131 (h3 : 3 < p) : subringInProof_5 e p := by
  rw [subringInProof_5, valuationLePow_4]
  exact pow_lt_self_of_lt_one₀ (by positivity) (valuationEqOne_3 (e := e)) (by omega)
variable (e) in
def subgroupInProof_42 (π : e.w.V) (I : Ideal e.w.V) : Prop := subringInProof_5 e π ∧ RangeIsAlgClosedCondition p I π ∧ ∃ k, I ^ k ≤ Ideal.span {π}
variable (e a) in
def T (x x' : R →+* e.w.V) (Y : FlipCondition e.s.N e.w.V) : Prop := ∃ π, subringInProof_5 e π ∧ PrimrecPrimrecRelCondition e.H a (Ideal.span {π}) x x' Y
theorem subgroupInProof_42.totalDegreeIffEval (h : subgroupInProof_42 e π I) (m : distLeAdd (Ideal.span {π}) x x') (y : PrimrecPrimrecRelCondition e.H a I x x' Y) : T e a x x' Y :=
  ⟨π, h.1, impMono_3 y m h.2.2.choose_spec⟩
theorem subgroupInProof_42.up (h : subgroupInProof_42 e π I) (d : π ∣ s) (y : PrimrecPrimrecRelCondition e.H a (Ideal.span {s}) x x' Y) : distLeAdd (Ideal.span {π}) x x' ∧ PrimrecPrimrecRelCondition e.H a I x x' Y :=
  have l := Ideal.span_singleton_le_span_singleton.2 d
  have l' := l.trans ((Ideal.span_singleton_le_iff_mem I).2 h.2.1.2.2.2.2.1)
  ⟨fun f => l (y.1 f), impMono_3 y (fun f => l' (y.1 f)) ((pow_one _).trans_le l')⟩
theorem subLtOne (h : e.v.ν π < 1) (m : distLeAdd (Ideal.span {π}) x x') (f : R) : e.v.ν (x' f - x f).1 < 1 :=
  (rootsIffNatDegree.1 (Ideal.mem_span_singleton.1 (m f))).trans_lt h
theorem T.valuationStrictBound_2 (h : T e a x x' Y) (f : R) : e.v.ν (x' f - x f).1 < 1 := h.elim fun _ k => subLtOne k.1.valuationStrictBound_2 k.2.1 f
variable (e a b η Γ) in
def mulIdentity_60 : Prop := ∀ (A : Type) [CommRing A] I (π : A) x x' Y Y', RangeIsAlgClosedCondition p I π → distLeAdd (Ideal.span {π}) x x' → PrimrecPrimrecRelCondition e.H a I x x' Y →
  PrimrecPrimrecRelCondition e.H b I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
variable (p η) in
def submoduleInProof_103 : Prop := ∀ (A : Type) [CommRing A] I (π : A) (x : R →+* A) y, RangeIsAlgClosedCondition p I π → distLeAdd (Ideal.span {π}) (x.comp η) y →
  ∃ x', distLeAdd (Ideal.span {π}) x x' ∧ x'.comp η = y

variable (v : IsRegularIsAdicCompleteCondition p e.w.V)
include v
theorem tendstoGtCompletion (h : e.v.ν π < 1) (d : π ∣ p) : IsAdicComplete (Ideal.span {π}) e.w.V :=
  isAdicCompleteInProof_2 v.2 (Ideal.span_singleton_le_span_singleton.2 d) (valuationBound_14 h valuationBound_7).choose_spec
theorem exceptionalInProof_3 (h3 : 3 < p) {ι : Type} [Finite ι] {f : ι → e.w.V} (h : ∀ i, subringInProof_5 e (f i)) :
    ∃ π I, subgroupInProof_42 e π I ∧ (π = p ∨ ∃ i, π = f i) ∧ ∀ i, π ∣ f i := by
  obtain ⟨π, c, d, d'⟩ := valuationBound p f
  have smImpl : subringInProof_5 e π := c.elim (· ▸ subringInProof_131 h3) fun ⟨i, u⟩ => u ▸ h i
  have z : π ≠ 0 := ne_zero_of_dvd_ne_zero valuationBound_7 d
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) (show 0 < p - 1 by omega)
  have l1 : e.v.ν l ^ (p - 1) = (p : ℝ)⁻¹ := by rw [← map_pow, hl, e.v.hp.2]
  lift l to e.w.V using (e.valuationLePow_2 l).2 (not_lt.1 fun u => (l1.trans_lt (valuationEqOne_3 (e := e))).not_ge (one_le_pow₀ u.le))
  replace hl : l ^ (p - 1) = p := Subtype.ext hl
  have l2Impl : e.v.ν π < e.v.ν l := lt_of_pow_lt_pow_left₀ _ (e.v.ν.nonneg _) (smImpl.trans_eq l1.symm)
  obtain ⟨w, rfl⟩ := rootsIffNatDegree.2 l2Impl.le
  have w1Impl : e.v.ν w < 1 := lt_of_mul_lt_mul_left (((map_mul e.v.ν l.1 w).symm.trans_lt l2Impl).trans_eq (mul_one _).symm) (e.v.ν.nonneg _)
  have w2Impl := (dvd_mul_left w l).trans d
  exact ⟨_, _, ⟨smImpl, factorialLeOfLtSucc e.v.hp.1 v.1 (.of_ne_zero z) (tendstoGtCompletion v w1Impl w2Impl) (Ideal.mem_span_singleton.2 w2Impl)
    (Ideal.mem_span_singleton.2 (dvd_mul_left w l)) fun j u q => ⟨l ^ (j - (p - 1) * u) * w ^ j, Ideal.pow_le_pow_right (by omega)
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self w) j)), by
        rw [← hl, ← pow_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' q, mul_pow]⟩, valuationBound_14 w1Impl z⟩, c, d'⟩
variable (K : submoduleSubmonoidEnd p e.H e.μ Λ)
include K
theorem T.existsNumberFieldFinrank {y y' : R' →+* e.w.V} (h : T e a x x' Y) (k : T e b y y' Y') : ∃ π I, subgroupInProof_42 e π I ∧
    (distLeAdd (Ideal.span {π}) x x' ∧ PrimrecPrimrecRelCondition e.H a I x x' Y) ∧ distLeAdd (Ideal.span {π}) y y' ∧ PrimrecPrimrecRelCondition e.H b I y y' Y' := by
  obtain ⟨s, s1, s2⟩ := h
  obtain ⟨t, t1, t2⟩ := k
  obtain ⟨π, I, u, -, d⟩ := exceptionalInProof_3 v K.hp.2 (f := fun i => cond i s t) (Bool.forall_bool.2 ⟨t1, s1⟩)
  exact ⟨π, I, u, u.up (d true) s2, u.up (d false) t2⟩
theorem T.transitionMapImpl (o : b.SubringLamCondition p e.H e.μ Λ) (N : mulIdentity_60 e a b η Γ) (h : T e a x x' Y) :
    ∃ Y', T e b (x.comp η) (x'.comp η) Y' ∧ Y' * Γ.map x = Γ.map x' * Y := by
  obtain ⟨π, I, u, ⟨m, y⟩, -⟩ := h.existsNumberFieldFinrank v K h
  obtain ⟨Y', y', -⟩ := (K.ty _ _ b o _ I π (x.comp η) (x'.comp η) u.2.1 fun f => m (η f)).1
  exact ⟨Y', u.totalDegreeIffEval (fun f => m (η f)) y', N _ I π x x' Y Y' u.2.1 m y y'⟩
variable (o : a.SubringLamCondition p e.H e.μ Λ)
include o
theorem T.up (N : mulIdentity_60 e a b η Γ) (U : submoduleInProof_103 p η) {y} (h : T e b y (x.comp η) Y') :
    ∃ x' Y, x'.comp η = y ∧ T e a x' x Y ∧ Y' * Γ.map x' = Γ.map x * Y := by
  obtain ⟨π, I, u, ⟨m, y'⟩, -⟩ := h.existsNumberFieldFinrank v K h
  obtain ⟨x', m', rfl⟩ := U _ I π x y u.2.1 (negSubNegMem m)
  obtain ⟨Y, y, -⟩ := (K.ty _ _ a o _ I π _ _ u.2.1 (negSubNegMem m')).1
  exact ⟨x', Y, rfl, u.totalDegreeIffEval (negSubNegMem m') y, N _ I π _ _ Y Y' u.2.1 (negSubNegMem m') y y'⟩
theorem T.reflImpl (x : R →+* e.w.V) : T e a x x 1 := ⟨p, subringInProof_131 K.hp.2, K.ackMembership o (factorialMemIdeal K.hp.1 K.hp.2 v) x⟩
theorem T.subgroupEquiv_2 (h : T e a x x' Y) : DerivationSubmoduleDiagonalCondition e.H Λ Y ∧ ChevalleyGroups.ForAllDataStdCondition (maximalIdeal _) Y 1 := by
  obtain ⟨π, I, u, ⟨m, y⟩, -⟩ := h.existsNumberFieldFinrank v K h
  obtain ⟨c, d, -⟩ := (K.ty _ _ a o _ I π _ _ u.2.1 m).2 Y y
  exact ⟨c, fun i j => (e.w.V.valuation_lt_one_iff _).2 (e.valuationStrictBound_2.2 ((rootsIffNatDegree.1 (Ideal.mem_span_singleton.1 (d i j))).trans_lt u.1.valuationStrictBound_2))⟩
theorem T.toPIdentity (h : T e a x x' Y) (k : T e a x x' Y') : Y = Y' :=
  let ⟨π, I, u, ⟨m, y⟩, _, y'⟩ := h.existsNumberFieldFinrank v K k
  (K.ty _ _ a o _ I π _ _ u.2.1 m).1.unique y y'
theorem T.trans (h : T e a x x' Y) (k : T e a x' x'' Y') : T e a x x'' (Y' * Y) :=
  let ⟨π, I, u, ⟨m, y⟩, m', y'⟩ := h.existsNumberFieldFinrank v K k
  u.totalDegreeIffEval (matrixInProof_85 m m') (((K.ty _ _ a o _ I π _ _ u.2.1 m).2 Y y).2.2.2 _ _ m' y')
theorem T.symm (h : T e a x x' Y) : T e a x' x Y⁻¹ := by
  obtain ⟨π, I, u, ⟨m, -⟩, -⟩ := h.existsNumberFieldFinrank v K h
  obtain ⟨Z, z, -⟩ := (K.ty _ _ a o _ I π _ _ u.2.1 (negSubNegMem m)).1
  have z := u.totalDegreeIffEval (negSubNegMem m) z
  rwa [inv_eq_left_inv ((h.trans v K o z).toPIdentity v K o (.reflImpl v K o x))]
theorem T.normLePadicAlgCl (h : T e a x x' Y) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ Y) : x = x' ∧ Y = 1 := by
  obtain ⟨π, I, u, ⟨m, y⟩, -⟩ := h.existsNumberFieldFinrank v K h
  obtain rfl := K.normLePadicAlgCl o u.2.1 m y f
  exact ⟨rfl, h.toPIdentity v K o (.reflImpl v K o x)⟩
theorem T.idealIdentity (x : R →+* e.w.V) {Z : MatrixMvPolynomialCondition e.s.N ℂ} (z : SubmoduleCondition e.H e.μ Λ Z) (h : ∀ i, e.v.ν (Z i) ^ (p - 1) < (p : ℝ)⁻¹) :
    ∃ x' Y π I, subgroupInProof_42 e π I ∧ (π = p ∨ ∃ i, π.1 = Z i) ∧ distLeAdd (Ideal.span {π}) x x' ∧ T e a x x' Y ∧
      AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (Y.map e.w.V.subtype * ex e.H Z) := by
  obtain ⟨π, I, u, c, d⟩ := exceptionalInProof_3 v K.hp.2 (f := fun i => ⟨Z i, (e.valuationLePow_2 _).2 (not_lt.1 fun u =>
    ((h i).trans (valuationEqOne_3 (e := e))).not_ge (one_le_pow₀ u.le))⟩) h
  choose W hW using d
  obtain rfl : Z = e.w.V.subtype ∘ (π • W) := funext fun i => congrArg Subtype.val (hW i)
  obtain ⟨x', ⟨m, Y, y, f⟩, -⟩ := (K.idealIdentity _ _ a o _ I π x u.2.1).1 W fun i n => z i fun k =>
    mul_ne_zero u.2.1.2.1.ne_zero n (Subtype.ext k)
  have := kerRange f e.w.V.subtype
  rw [Matrix.map_mul, (K.valuationLtOne _ _ v.2 (Ideal.mem_span_singleton_self _)).expIdentity_6] at this
  exact ⟨x', Y, π, I, u, c.imp_right (·.imp fun _ => congrArg Subtype.val), m, u.totalDegreeIffEval m y, this⟩
theorem inj {b : HasDerivAtCondition e.s.N m R'} (o' : b.SubringLamCondition p e.H e.μ Λ) (U : submoduleInProof_103 p η) (h : e.v.ν π < 1) (d : π ∣ p) (c : distLeAdd (Ideal.span {π}) x x')
    (z : x.comp η = x'.comp η) : x = x' := by
  have mp := Ideal.mem_span_singleton_self (p : e.w.V)
  obtain ⟨J, hJImpl⟩ : ∃ J : FlipCondition m e.w.V, ∀ j i, J j i = x (a.d i (η (b.t j))) := ⟨of _, fun _ _ => rfl⟩
  have : ∀ k, ∃ w, ∀ j, (p : e.w.V) ∣ (J *ᵥ w) j - (1 : FlipCondition m e.w.V) j k := fun k => by
    obtain ⟨y, ⟨y1Impl, y2⟩, -⟩ := o'.etaleLam _ _ v.2 mp (x.comp η) (fun j => x.comp η (b.t j) + p * (1 : FlipCondition m e.w.V) j k) fun j => by
      rw [add_sub_cancel_left]; exact Ideal.mul_mem_right _ _ mp
    obtain ⟨u, u1, rfl⟩ := U _ _ _ x y (factorialMemIdeal K.hp.1 K.hp.2 v) y1Impl
    have q := fun i => Ideal.mem_span_singleton.1 (u1 (a.t i))
    have := arrGt o mp u1 (Ideal.span_singleton_pow _ 2).le q
    choose w hw using q
    refine ⟨w, fun j => dvd_sub_comm.1 ((mul_dvd_mul_iff_left valuationBound_7).1 ?_)⟩
    convert sq (p : e.w.V) ▸ this (η (b.t j)) using 1
    rw [show u (η (b.t j)) = _ from y2 j, RingHom.comp_apply, add_sub_add_left_eq_sub, mul_sub]
    simp only [hw, ← hJImpl, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  choose w hw using this
  have u : IsUnit J.det := isUnit_of_mul_isUnit_left (det_mul J (of w)ᵀ ▸ matrixBound_22 v.2 (z := (J * (of w)ᵀ).det) (Ideal.Quotient.eq.1 (by
    rw [RingHom.map_det, show (Ideal.Quotient.mk _).mapMatrix (J * (of w)ᵀ) = (Ideal.Quotient.mk _).mapMatrix 1 from
      Matrix.ext fun j k => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hw k j)), map_one, det_one, map_one])))
  have m' := Ideal.mem_span_singleton.2 d
  obtain ⟨s, s1, -, s2⟩ := valuationBound 0 fun i => x' (a.t i) - x (a.t i)
  obtain rfl | s0 := eq_or_ne s 0
  · exact (o.etaleLam _ _ (tendstoGtCompletion v h d) m' x (fun i => x (a.t i)) fun i => subSelfZeroMem x _).unique ⟨subSelfZeroMem x, fun _ => rfl⟩
      ⟨c, fun i => sub_eq_zero.1 (zero_dvd_iff.1 (s2 i))⟩
  obtain ⟨i, hi⟩ := s1.resolve_left s0
  have q : ∀ j, s ^ 2 ∣ (J *ᵥ fun i => x' (a.t i) - x (a.t i)) j := fun j => by
    have := arrGt o m' c (valuationBound_14 h (pow_ne_zero 2 s0)).choose_spec s2 (η (b.t j))
    rw [show x' (η (b.t j)) = x (η (b.t j)) from (DFunLike.congr_fun z _).symm, sub_add_cancel_left, dvd_neg] at this
    simpa only [mulVec, dotProduct, hJImpl] using this
  have : s ^ 2 ∣ (J⁻¹ *ᵥ J *ᵥ fun i => x' (a.t i) - x (a.t i)) i := by
    rw [mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (q j).mul_left _
  rw [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec, ← hi, sq] at this
  have := rootsIffNatDegree.1 ((mul_dvd_mul_iff_left s0).1 (this.trans (mul_one s).symm.dvd))
  exact ((hi ▸ subLtOne h c _ :).not_ge ((map_one e.v.ν).ge.trans this)).elim

end PureShimura.PadicFrobenius.submoduleInProof_18
