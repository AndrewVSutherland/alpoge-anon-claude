import P.SiegelThetaBounds.ThetaCharacteristics.EvenQuotientGroup
import P.SiegelThetaBounds.ThetaCharacteristics.RangeRestrictFieldEquivUnionAssoc
import P.SiegelModularVarieties.LieNormalizers.BinaryPolynomial
import P.SiegelThetaBounds.ThetaNullValues.ValuationSubringValueGroupCondition

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.K
open Matrix Complex SiegelModularVarieties
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 mvPolynomialPolynomial_3 relIndexIdentity matrixInProof_49 CardSubalgebraCondition)
variable {g r M : ℕ}

@[simp] theorem inlCastAdd (η : LtImpl g) (i : Fin g) : inrGtEqMatrix (r := r) η (.inl (Fin.castAdd r i)) = η (.inl i) := by simp [inrGtEqMatrix, e3Impl]
@[simp] theorem inrCastAdd (η : LtImpl g) (i : Fin g) : inrGtEqMatrix (r := r) η (.inr (Fin.castAdd r i)) = η (.inr i) := by simp [inrGtEqMatrix, e3Impl]
@[simp] theorem inlEqZero_6 (η : LtImpl g) (i : Fin r) : inrGtEqMatrix η (.inl (Fin.natAdd g i)) = 0 := by simp [inrGtEqMatrix, e3Impl]
@[simp] theorem inrEqZero_3 (η : LtImpl g) (i : Fin r) : inrGtEqMatrix η (.inr (Fin.natAdd g i)) = 0 := by simp [inrGtEqMatrix, e3Impl]
theorem castAddNeNatAdd_4 (i : Fin g) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd g j := fun e => by
  have := congrArg Fin.val e
  simp at this; omega
theorem aEqB_19 {α : Type} {a b : idealMvPowerSeries_2 (g + r) → α} (h1 : ∀ i, a (.inl (Fin.castAdd r i)) = b (.inl (Fin.castAdd r i)))
    (h2 : ∀ i, a (.inr (Fin.castAdd r i)) = b (.inr (Fin.castAdd r i)))
    (h3 : ∀ i, a (.inl (Fin.natAdd g i)) = b (.inl (Fin.natAdd g i)))
    (h4 : ∀ i, a (.inr (Fin.natAdd g i)) = b (.inr (Fin.natAdd g i))) : a = b :=
  funext fun i => match i with
    | .inl i => Fin.addCases (motive := fun i => a (.inl i) = b (.inl i)) h1 h3 i
    | .inr i => Fin.addCases (motive := fun i => a (.inr i) = b (.inr i)) h2 h4 i
def toFunMapAdd_5 (r : ℕ) : LtImpl g →ₗ[ℤ] LtImpl (g + r) where
  toFun := inrGtEqMatrix
  map_add' a b := aEqB_19 (by simp) (by simp) (by simp) (by simp)
  map_smul' k a := aEqB_19 (by simp) (by simp) (by simp) (by simp)
theorem inrGtIdentity (a b : LtImpl g) : inrGtEqMatrix (r := r) (a + b) = inrGtEqMatrix a + inrGtEqMatrix b := (toFunMapAdd_5 r).map_add a b
theorem mapSmulElim (k : ℤ) (a : LtImpl g) : inrGtEqMatrix (r := r) (k • a) = k • inrGtEqMatrix a := (toFunMapAdd_5 r).map_smul k a
def up (m : Fin r → ℤ) : LtImpl (g + r) := Sum.elim 0 (Fin.addCases 0 m)
def degreeOfEqMinpoly (a : LtImpl (g + r)) : LtImpl g := a ∘ Sum.map (Fin.castAdd r) (Fin.castAdd r)
theorem mvPowerSeriesIdentity (a : LtImpl (g + r)) : a = up (fun j => a (.inr (Fin.natAdd g j))) + inrGtEqMatrix (degreeOfEqMinpoly a) +
    ∑ j, a (.inl (Fin.natAdd g j)) • low ℤ g j :=
  aEqB_19 (by simp [up, degreeOfEqMinpoly, low, Pi.single_apply, castAddNeNatAdd_4]) (by simp [up, degreeOfEqMinpoly, low]) (by simp [up, low, Pi.single_apply])
    (by simp [up, low])
theorem sumEqAlgebraMap (m : Fin r → ℤ) : up (g := g) m = ∑ j, m j • up (Pi.single j 1) :=
  aEqB_19 (by simp [up]) (by simp [up]) (by simp [up]) (by simp [up, Pi.single_apply])
def sigmaInProof (o : Ox r) (j : Fin r) : ℤ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0

theorem sigmaIdentity_2 (hM : 0 < M) {L : ℕ} (hL : 0 < L) (c₀ : toLexInProof g M) (T : Pt (g + r)) (o : Ox r) (c : toLexInProof g M) :
    mulNotMemNonunits (M * L) c₀ T ((-(4 * (M * L)) : ℤ) • up (sigmaInProof o) + (4 * L : ℤ) • inrGtEqMatrix fun i => ((c i : ℕ) : ℤ)) =
      F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T (o, c) := by
  have : (M : ℚ) ≠ 0 := by positivity
  have : (L : ℚ) ≠ 0 := by positivity
  rw [mulNotMemNonunits, F.totalDegreeEqAeval, OptimalSubvarieties.co.eq_1 M T (o, c)]
  congr 2
  refine aEqB_19 (fun i => ?_) (fun i => ?_) (fun i => by simp [up]) fun i => ?_
  · simp [up]; field_simp
  · simp [up]; field_simp
  · cases o with
    | none => simp [up, sigmaInProof]
    | some p =>
      simp only [up, sigmaInProof, Pi.add_apply, Pi.smul_apply, Sum.elim_inr, Fin.addCases_right, inrEqZero_3, Option.elim_some]
      split_ifs
      · simp; field_simp
      · simp
theorem mulIdentity_173 {q : ℕ} (hq : 0 < q) (L : ℕ) (c₀ : toLexInProof g M) (T : Pt (g + r)) (a : LtImpl (g + r)) :
    mulNotMemNonunits (q * L) c₀ T ((q : ℤ) • a) = mulNotMemNonunits L c₀ T a := by
  have : (q : ℚ) ≠ 0 := by positivity
  rw [mulNotMemNonunits, mulNotMemNonunits]; congr 2; funext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [mul_left_comm, mul_div_mul_left _ _ this]

theorem mulGt_93 {F : Type} [Field F] {h : ℤ} {ζ : ℤ → F} {u : LtImpl (g + r) → F} (S : PureEvenAevalIdentityOddData h ζ u) {c : F} (c0 : c ≠ 0) :
    PureEvenAevalIdentityOddData h ζ fun a => c * u a :=
  ⟨hPowIdentity_8.mulGt_6 S.pure c, fun a => by rw [S.even], fun a n => by rw [S.mapsToIdentity, mul_left_comm],
    fun a j => by rw [S.low, mul_left_comm], fun a b d e y hy => by
      have := congrArg (c ^ 4 * ·) (S.cardEqSum a b d e y hy)
      simp only [Finset.mul_sum] at this
      refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun i _ => by ring)),
    fun a => (S.nz a).imp fun _ he => mul_ne_zero c0 he⟩

theorem matrixInProof_318 (subIsSymm : MatrixCoreConditionCondition) {L : ℕ} (hL : 0 < L) (c₀ : toLexInProof g M) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r)
    (n0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) : PureEvenAevalIdentityOddData (2 * (L : ℤ)) (matrixInProof_49 (2 * L)) (mulNotMemNonunits L c₀ T) := by
  have S := subIsSymm g r (2 * L) (by omega) T hT
  have e : mulNotMemNonunits L c₀ T = fun a => (OptimalSubvarieties.co M T (none, c₀))⁻¹ * linearIndependentEqInl T fun i => (a i : ℚ) / (2 * (2 * L : ℕ)) := by
    funext a; rw [mulNotMemNonunits, div_eq_inv_mul]; congr 2; funext i; push_cast; ring
  rw [e]
  exact mulGt_93 S (inv_ne_zero n0)

section
variable {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : LtImpl (g + r) → F}
theorem lowEqAevalIdentity (S : PureEvenAevalIdentityOddData h ζ u) (j : Fin r) (k : ℤ) (a : LtImpl (g + r)) :
    u (a + k • low ℤ g j) = ζ (k * aevalIdentity_2 (low ℤ g j) a) * u a := by
  have nat : ∀ (n : ℕ) a, u (a + (n : ℤ) • low ℤ g j) = ζ (n * aevalIdentity_2 (low ℤ g j) a) * u a := fun n a => by
    induction n with
    | zero => simp [S.pure.z0]
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, S.low, ih, ← mul_assoc, ← S.pure.addLePow_4]
      congr 2; rw [hPowIdentity_8.aevalIdentityIdentity_10, hPowIdentity_8.aevalIdentityIdentity_13, hPowIdentity_8.aevalIdentityEqZero_9]; ring
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact nat n a
  · have := nat n (a + -(n : ℤ) • low ℤ g j)
    rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero] at this
    rw [this, ← mul_assoc, ← S.pure.addLePow_4, hPowIdentity_8.aevalIdentityIdentity_10, hPowIdentity_8.aevalIdentityIdentity_13, hPowIdentity_8.aevalIdentityEqZero_9, mul_zero, add_zero, neg_mul,
      neg_add_cancel, S.pure.z0, one_mul]
theorem lowIdentity_3 (S : PureEvenAevalIdentityOddData h ζ u) (d : ℤ) (k : Fin r → ℤ) (a : LtImpl (g + r)) :
    ∃ n, u (a + ∑ j, (d * k j) • low ℤ g j) = ζ (d * n) * u a := by
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => exact ⟨0, by simp [S.pure.z0]⟩
  | insert j s hj ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨_, by rw [Finset.sum_insert hj, add_comm (_ • _), ← add_assoc, lowEqAevalIdentity S, hn, ← mul_assoc, ← S.pure.addLePow_4,
      mul_assoc d, ← mul_add]⟩
end

theorem addBound_74 (subIsSymm : MatrixCoreConditionCondition) (tr : FlipClosedCondition) : ∃ e : ℕ, ∀ g r M (c₀ : toLexInProof g M), 4 ∣ M → 0 < M → ∀ T ∈ detEqUniv g r,
    OptimalSubvarieties.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ → Γ)
    (A : Subring ℂ) (K B : Γ), 1 ≤ K → 1 ≤ B → (∀ a, mulNotMemNonunits (M * L) c₀ T a ∈ A) →
    (∀ k, matrixInProof_49 (2 * (M * L)) k ∈ A ∧ ν (matrixInProof_49 (2 * (M * L)) k) = 1) → (∀ x ∈ A, ∀ y ∈ A, ν (x * y) = ν x * ν y) →
    (∀ x ∈ A, ∀ f : (idealMvPowerSeries_2 g → Fin 2) → ℂ, (∀ i, f i ∈ A) → 2 ^ g * x = ∑ i, f i → ∃ i, ν x ≤ K * ν (f i)) →
    (∀ a : LtImpl (g + r), ∃ m : LtImpl g, ν (mulNotMemNonunits (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • inrGtEqMatrix m)) ≠ 0) →
    (∀ c, ν (F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T c) ≤ B) →
    (∃ U, ExpConditionInlCondition U ∧ ∀ c ∈ U, 1 ≤ B * ν (F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T c)) → ∀ (a : LtImpl (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n → ν (mulNotMemNonunits (M * L) c₀ T a) ≤ (B * K) ^ (e * (n ^ 2 + 1)) ∧
      ∃ m : LtImpl g, 1 ≤ (B * K) ^ (e * (n ^ 2 + 1)) * ν (mulNotMemNonunits (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • inrGtEqMatrix m)) := by
  obtain ⟨e, tr⟩ := tr
  refine ⟨3 * ((e + 2) * e), ?_⟩
  rintro g r M c₀ ⟨q, hq⟩ hM T hT n0 L hL Γ _ ν A K B hK hB powMemMem onePointSubfield mul triImpl nz hupImpl ⟨U, ⟨⟨U₀, U1Impl, U2Impl⟩, submonoidInProof_8⟩, lo⟩ a n hn
  have analyticAtInProof : 0 < M * L := Nat.mul_pos hM hL
  have S := matrixInProof_318 subIsSymm analyticAtInProof c₀ hT n0
  have co := sigmaIdentity_2 hM hL c₀ T
  generalize mulNotMemNonunits (M * L) c₀ T = u at *
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = (M * L : ℕ) := ⟨_, rfl⟩
  have hl' : (M : ℤ) * L = l := by rw [hl]; push_cast; rfl
  have hltInProof : l = 4 * L * q := by rw [← hl', hq]; push_cast; ring
  rw [← hl] at S nz ⊢
  rw [hl'] at co hn
  let φ : LtImpl (g + r) → Γ := fun a => ν (u a)
  have idealEqTop : ∀ {a b k}, u a = matrixInProof_49 (2 * (M * L)) k * u b → φ a = φ b := fun {a b k} h => by
    simp only [φ]; rw [h, mul _ (onePointSubfield k).1 _ (powMemMem b), (onePointSubfield k).2, one_mul]
  have red : ∀ (a : LtImpl (g + r)) (m : LtImpl g), ∃ c : idealMvPowerSeries_2 g → Fin 4, φ (a + l • inrGtEqMatrix m) = φ (a + l • inrGtEqMatrix fun i => ((c i : ℕ) : ℤ)) := fun a m => by
    have : ∀ i, ∃ (c : Fin 4) (k : ℤ), m i = (c : ℕ) + 4 * k := fun i =>
      ⟨⟨(m i % 4).toNat, by omega⟩, m i / 4, by simp only; omega⟩
    choose c k h using this
    refine ⟨c, Eq.trans (congrArg φ ?_) (idealEqTop (S.mapsToIdentity _ k))⟩
    rw [show m = (fun i => ((c i : ℕ) : ℤ)) + (4 : ℤ) • k from funext h, inrGtIdentity, mapSmulElim]; module
  choose cm hcmImpl using fun a : LtImpl (g + r) => Finite.exists_max fun c : idealMvPowerSeries_2 g → Fin 4 => φ (a + l • inrGtEqMatrix fun i => ((c i : ℕ) : ℤ))
  let ψ : LtImpl (g + r) → Γ := fun a => φ (a + l • inrGtEqMatrix fun i => ((cm a i : ℕ) : ℤ))
  have le : ∀ (a : LtImpl (g + r)) (m : LtImpl g), φ (a + l • inrGtEqMatrix m) ≤ ψ a := fun a m => by obtain ⟨c, h⟩ := red a m; exact h.trans_le (hcmImpl a c)
  have aMemIntermediateField_2 : ∀ a, φ a ≤ ψ a := fun a => by simpa [show inrGtEqMatrix (r := r) (0 : LtImpl g) = 0 from (toFunMapAdd_5 r).map_zero] using le a 0
  have pB : ∀ o, ψ ((-(4 * l)) • up (sigmaInProof o)) ≤ B := fun o => by
    have q0 : 0 < q := by omega
    have := hupImpl (o, fun i => ⟨q * cm ((-(4 * l)) • up (sigmaInProof o)) i, by
      exact (Nat.mul_lt_mul_of_pos_left (Fin.is_lt _) q0).trans_eq (by omega)⟩)
    rw [← co] at this
    refine le_of_eq_of_le (congrArg φ ?_) this
    congr 1
    conv_lhs => rw [hltInProof, mul_smul, ← mapSmulElim, ← hltInProof]
    rfl
  have finsuppStrictBound : (-(4 * l)) • up (g := g) (sigmaInProof (none : Ox r)) = 0 :=
    aEqB_19 (by simp [up]) (by simp [up]) (by simp [up]) (by simp [up, sigmaInProof])
  obtain ⟨-, t2, t3Impl, univPiFinset⟩ := tr _ _ Γ (l • toFunMapAdd_5 r).toAddMonoidHom 2 K B φ ψ ⟨⟨hK, hB⟩, fun a => congrArg ν (S.even a),
    fun a b c d y h => by
      have modelInProof : ∀ a b c d, u a * u b * u c * u d ∈ A ∧ ν (u a * u b * u c * u d) = φ a * φ b * φ c * φ d :=
        fun a b c d => ⟨mul_mem (mul_mem (mul_mem (powMemMem a) (powMemMem b)) (powMemMem c)) (powMemMem d), by
          rw [mul _ (mul_mem (mul_mem (powMemMem a) (powMemMem b)) (powMemMem c)) _ (powMemMem d), mul _ (mul_mem (powMemMem a) (powMemMem b)) _ (powMemMem c),
            mul _ (powMemMem a) _ (powMemMem b)]⟩
      obtain ⟨i, hi⟩ := triImpl _ (modelInProof a b c d).1 _ (fun i => mul_mem (onePointSubfield _).1 (modelInProof _ _ _ _).1) (S.cardEqSum a b c d y h)
      rw [(modelInProof _ _ _ _).2, mul _ (onePointSubfield _).1 _ (modelInProof _ _ _ _).1, (onePointSubfield _).2, one_mul, (modelInProof _ _ _ _).2, mul_smul] at hi
      exact ⟨relIndexIdentity i, hi⟩, le, fun a => ⟨_, rfl⟩, finsuppStrictBound ▸ pB none, fun m => by
      obtain ⟨c, hc, h⟩ := U1Impl.2 m
      choose k hk using h
      have := lo _ (U2Impl c hc)
      rw [← co, finsuppStrictBound, zero_add] at this
      refine ⟨k, this.trans_eq (congrArg (B * φ ·) ?_)⟩
      change _ = l • inrGtEqMatrix _
      rw [← mapSmulElim, ← mapSmulElim, ← hl']
      congr 1; funext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linear_combination (L : ℤ) * hk i⟩ fun a h => by
    obtain ⟨m, hm⟩ := nz a
    exact hm (le_zero_iff.1 (h ▸ le a m))
  have z1Impl : 1 ≤ K * B := one_le_mul hK hB
  have lieInProof_7 : ∀ o, ψ ((-(4 * l)) • up (sigmaInProof o)) ≤ B * (K * B) ^ e ∧ 1 ≤ B * (K * B) ^ e * ψ ((-(4 * l)) • up (sigmaInProof o)) :=
    fun o => ⟨(pB o).trans (le_mul_of_one_le_right' (one_le_pow₀ z1Impl)), by
      obtain ⟨c, hc⟩ := submonoidInProof_8 o
      have := lo _ hc
      rw [← co] at this
      rw [mul_assoc]
      refine this.trans (mul_le_mul' le_rfl ((aMemIntermediateField_2 _).trans (t2 _ _ M hM ⟨(4 : ℤ) • fun i => ((c i : ℕ) : ℤ), ?_⟩)))
      change l • inrGtEqMatrix _ = _
      rw [mapSmulElim, ← hl']; module⟩
  have e1 : ∀ i : Fin r, sigmaInProof (some ⟨(i, i), le_rfl⟩) = Pi.single i 1 := fun i => by
    funext j; simp [sigmaInProof, Pi.single_apply]
  have e2 : ∀ (i i' : Fin r) (h : i < i'), (-(4 * l)) • up (g := g) (sigmaInProof (some ⟨(i, i'), h.le⟩)) =
      (-(4 * l)) • up (Pi.single i 1) + (-(4 * l)) • up (Pi.single i' 1) := fun i i' h => by
    rw [← smul_add]; congr 1
    refine aEqB_19 (by simp [up]) (by simp [up]) (by simp [up]) fun j => ?_
    by_cases a1 : j = i
    · simp [up, sigmaInProof, a1, h.ne]
    · simp [up, sigmaInProof, a1, Pi.single_apply]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 * (M * L) := ⟨_, rfl⟩
  have hN' : (N : ℤ) = 4 * l := by rw [hN, hl]; push_cast; rfl
  obtain ⟨s1, s2⟩ := univPiFinset r (fun i => (-(4 * l)) • up (Pi.single i 1)) (B * (K * B) ^ e)
    (fun j => -a (.inr (Fin.natAdd g j))) (N * n) (one_le_mul hB (one_le_pow₀ z1Impl)) (fun i => e1 i ▸ lieInProof_7 _)
    (fun i i' ne => by
      rcases lt_or_gt_of_ne ne with h | h
      · exact e2 i i' h ▸ lieInProof_7 _
      · rw [add_comm]; exact e2 i' i h ▸ lieInProof_7 _) (by simpa [hN'] using hn)
  have ePImpl : ∑ j, -a (.inr (Fin.natAdd g j)) • (-(4 * l)) • up (g := g) (Pi.single j 1) =
      (4 * l) • up fun j => a (.inr (Fin.natAdd g j)) := by
    rw [sumEqAlgebraMap fun j => a _, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by module
  rw [ePImpl] at s1 s2
  have sh : ∀ m : LtImpl g, φ (N • a + l • inrGtEqMatrix m) = φ (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • inrGtEqMatrix m) := fun m => by
    obtain ⟨k, hk⟩ := lowIdentity_3 S (4 * l) (fun j => a (.inl (Fin.natAdd g j)))
      (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • inrGtEqMatrix m + (2 * (2 * l)) • inrGtEqMatrix (degreeOfEqMinpoly a))
    refine Eq.trans (congrArg φ ?_) ((idealEqTop hk).trans (idealEqTop (S.mapsToIdentity _ _)))
    conv_lhs => rw [← natCast_zsmul, hN', mvPowerSeriesIdentity a]
    simp only [mul_smul (4 * l), ← Finset.smul_sum]
    module
  rw [← show ψ (N • a) = _ from le_antisymm ((sh _).trans_le (le _ _)) ((sh _).symm.trans_le (le _ _))] at s1 s2
  obtain ⟨s3Impl, s4Impl⟩ := t3Impl a N
  have inlInr_2 : N ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have b : (K * B) ^ (e * (N ^ 2 + 1)) * (B * (K * B) ^ e * K * B) ^ (e * ((N * n) ^ 2 + 1)) ≤
      ((B * K) ^ (3 * ((e + 2) * e) * (n ^ 2 + 1))) ^ N ^ 2 := by
    have : B * (K * B) ^ e * K * B ≤ (K * B) ^ (e + 2) := by
      rw [mul_assoc _ K, pow_succ, pow_succ']
      exact mul_le_mul' (mul_le_mul' (le_mul_of_one_le_left' hK) le_rfl) le_rfl
    refine (mul_le_mul' le_rfl (pow_le_pow_left' this _)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_mul, mul_comm B, mul_pow N]
    refine pow_le_pow_right₀ z1Impl ?_
    obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero inlInr_2
    rw [hx]
    generalize n ^ 2 = y
    have : 3 * ((e + 2) * e) * (y + 1) * (x + 1) = e * (x + 1 + 1) + (e + 2) * (e * ((x + 1) * y + 1)) +
      e * (2 * (e + 2) * (x + 1) * y + (3 * e + 5) * x + 2 * e + 2) := by ring
    exact this ▸ Nat.le_add_right _ _
  refine ⟨(aMemIntermediateField_2 a).trans (le_of_pow_le_pow_left₀ inlInr_2 zero_le' (s3Impl.trans ((mul_le_mul' le_rfl s1).trans b))),
    fun i => ((cm a i : ℕ) : ℤ), (one_le_pow_iff_of_nonneg zero_le' inlInr_2).1 (s2.trans ((mul_le_mul' le_rfl s4Impl).trans ?_))⟩
  rw [mul_pow _ (ν _), ← mul_assoc, mul_comm (_ ^ (e * ((N * n) ^ 2 + 1)))]
  exact mul_le_mul' b le_rfl

theorem matrixEqM {l : ℕ} (hl : 0 < l) (k : ℤ) : matrixInProof_49 (2 * l) k ^ (32 * l ^ 2) = 1 := by
  rw [OfAssociativeAlgebraOfAssociativeTheory.matrixEqPow_4, ← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast,
    (OfAssociativeAlgebraOfAssociativeTheory.isPrimitiveRoot (by positivity)).pow_eq_one, _root_.one_zpow]

theorem inrLeValuation (subIsSymm : MatrixCoreConditionCondition) (tr : FlipClosedCondition) : ∃ e : ℕ, ∀ g r M (c₀ : toLexInProof g M), 4 ∣ M → 0 < M → ∀ T ∈ detEqUniv g r,
    OptimalSubvarieties.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (O : ValuationSubring ℂ) (B : O.ValueGroup), 1 ≤ B →
    (∀ c, O.valuation (F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T c) ≤ B) →
    (∃ U, ExpConditionInlCondition U ∧ ∀ c ∈ U, 1 ≤ B * O.valuation (F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T c)) → ∀ (a : LtImpl (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n →
      O.valuation (mulNotMemNonunits (M * L) c₀ T a) ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) ∧ ∃ m : LtImpl g,
      1 ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) * O.valuation (mulNotMemNonunits (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • inrGtEqMatrix m)) := by
  obtain ⟨e, h⟩ := addBound_74 subIsSymm tr
  refine ⟨e, fun g r M c₀ h4 hM T hT n0 L hL O B hB => ?_⟩
  have analyticAtInProof : 0 < M * L := Nat.mul_pos hM hL
  have v2 : 0 < O.valuation 2 := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 two_ne_zero)
  refine h g r M c₀ h4 hM T hT n0 L hL _ O.valuation ⊤ _ B
    (one_le_pow₀ ((one_le_inv₀ v2).2 ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)))) hB (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * L) ^ 2) (by positivity)).1 (by
      rw [← map_pow, matrixEqM analyticAtInProof, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => ?_) fun a => ?_
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (f i)
    refine ⟨i, ?_⟩
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos v2 g), ← map_pow, ← map_mul, e]
    exact O.valuation.map_sum_le fun k _ => hi k
  · obtain ⟨m, hm⟩ := (matrixInProof_318 subIsSymm analyticAtInProof c₀ hT n0).nz a
    exact ⟨(2 : ℤ) • m, O.valuation.ne_zero_iff.2 (by rwa [mapSmulElim, ← mul_smul, mul_comm _ (2 : ℤ)])⟩

theorem inrLeMul {a : LtImpl (g + r)} {L n : ℕ} (M : ℕ) (h : ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * n) :
    ∑ j, |((M : ℤ) • a) (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n := by
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg M)).trans_eq (by ring)

theorem dvdDvd_8 (subIsSymm : MatrixCoreConditionCondition) (tr : FlipClosedCondition) : ValuationSubringValueGroupCondition := by
  obtain ⟨e, h⟩ := inrLeValuation subIsSymm tr
  refine ⟨e, fun g r M c₀ hMDivisibility hM T hT O B n0 v2 hB h1 h2 L n a hL ha => ?_⟩
  have := (h g r M c₀ (Dvd.dvd.trans ⟨16, rfl⟩ hMDivisibility) hM T hT n0 L hL O B hB
    (fun c => ((O.valuation_le_one_iff _).2 (h1 c)).trans hB) h2 _ n (inrLeMul M ha)).1
  rwa [mulIdentity_173 hM, v2, inv_one, one_pow, mul_one] at this

end OptimalSubvarieties.ThetaGaloisOrbits.K
