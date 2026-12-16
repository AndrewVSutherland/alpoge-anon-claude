import P.MixedShimuraVarieties.MixedLieSubalgebras.PNeAlgebraicNumbers
import P.MixedShimuraVarieties.MixedLieSubalgebras.IsHomogeneousMonomialSelfOfNhdsWithin
import P.MixedShimuraVarieties.MixedSiegelBounds.LeAddRightSelfLeFactorial

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.S
open SiegelModularVarieties OptimalSubvarieties OptimalSubvarieties.hFMembershipIdentity
open SiegelOptimalBounds (ContainsSpecialLinearImpl E iteratedTower Le)
attribute [local irreducible] SiegelOptimalBounds.E SiegelOptimalBounds.iteratedTower

section
variable {i j R a b : ℕ}
theorem ad (h : Le i R a) (h' : Le j R b) : Le (max i j + 1) R (a + b) :=
  (h.mono (le_max_left _ _)).add (h'.mono (le_max_right _ _))
theorem evalGtIdentity (h : Le i R a) (h' : Le j R b) : Le (max i j + 1) R (a * b) :=
  (h.mono (le_max_left _ _)).mul (h'.mono (le_max_right _ _))
theorem evalIdentity_4 (h : Le i R a) (h' : Le j R b) : Le (max i j + 2) R (a ^ b) :=
  (h.mono (le_max_left _ _)).pow (h'.mono (le_max_right _ _))
theorem finiteDimensionalEqFinrank (k : ℕ) (h : Le i R a) : Le (k + i) R (iteratedTower k a) := fun hR => (SiegelOptimalBounds.succPowLePowRightLe k (h hR)).trans (SiegelOptimalBounds.addIdentity_19 _ _ _).le
theorem finrankEqSubmodule (a N x : ℕ) : a * (N + 2) ^ x + 1 ≤ (N + 2) ^ (a + x) := by
  have h1 : a + 1 ≤ (N + 2) ^ a := Nat.lt_pow_self (by omega)
  have h2 : 1 ≤ (N + 2) ^ x := Nat.one_le_pow _ _ (by omega)
  rw [pow_add]
  nlinarith
theorem boxLePow (n N e : ℕ) : (box n ((N + 2) ^ e)).card ≤ (N + 2) ^ ((2 + e) * ((n + n) * (n + n) * ((n + n) * (n + n)))) := by
  have := finrankEqSubmodule 2 N e
  rw [box, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, pow_mul]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  exact Nat.pow_le_pow_left (by omega) _
end

def SubringSpecCondition_2 : Prop := ∀ g M, subringInProof 6 g M → ∀ r R, repEqTop g r M R → ∃ e ≤ E 29 R, LieSubringCondition_3 g r e
def ProofCondition : Prop := ∀ g M, subringInProof 6 g M → ∀ r 𝔲 (D : distLeAdd g r M 𝔲), D.Spec

theorem cardEmpty (cn : SubringMvPolynomialCondition_5) {g r M R : ℕ} (addLePow_2 : subringInProof 6 g M) (finiteTypeEqSpec : repEqTop g r M R) (δ : ℕ) :
    MvPolynomialEmptyCondition g r M δ (iteratedTower (Fintype.card Empty + 40) (δ + 1 + Fintype.card Empty + E 9 R)) := fun L β S f Q a1 a2 a3 a4Impl => by
  obtain ⟨p, b1Impl, -, -, T, d, b2Impl, -, b3Impl, -, -, b4Impl, pointSubmoduleLePow⟩ := cn g M addLePow_2 r R finiteTypeEqSpec δ 1 Empty L β 1 S (fun _ => Empty.elim) f Q one_pos
    le_rfl a1 a2 (fun p hp => ⟨⟨(a3 p hp).1.1, p, (a3 p hp).1, fun i j => by simp⟩, (a3 p hp).2.1, (a3 p hp).2.2 _,
      fun i => i.elim⟩) (by rw [Real.one_rpow, mul_one]; exact Nat.cast_lt.2 a4Impl)
  exact ⟨p, b1Impl, T, b2Impl, b3Impl, b4Impl, fun t ht => ⟨(pointSubmoduleLePow t ht).1, _, (pointSubmoduleLePow t ht).2⟩⟩

theorem isAlgebraicMvPolynomial {M : ℕ} (h : 0 < M) : ex (1 / (2 * M ^ 2)) ∈ F.AlgebraicNumbersImpl := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have hζ : ex (1 / (2 * M ^ 2)) ^ (2 * M ^ 2) = 1 := by
    rw [OptimalSubvarieties.B.powEqI, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div_cancel (mul_ne_zero two_ne_zero (pow_ne_zero 2 hM)), ex, mul_one, Complex.exp_two_pi_mul_I]
  exact mem_algebraicClosure_iff.2 ⟨_, (Polynomial.monic_X_pow_sub_C (1 : ℚ) (n := 2 * M ^ 2) (by positivity)).ne_zero, by
    rw [map_sub, map_pow, Polynomial.aeval_X, hζ, map_one, map_one, sub_self]⟩

theorem topEqLam {R R' Q n M i x r w e c z N B : ℕ} (hR : ContainsSpecialLinearImpl R') (h : R ≤ R') (hQ : Q ≤ R') (hn : n ≤ R) (hM : M ≤ R) (hi : i ≤ R)
    (hr : r ≤ R) (hx : x ≤ r * r + 1) (he : e ≤ R') (hc : c ≤ i.factorial * (4 * M) ^ (x * i)) (hz : z = 0) (hw : w ≤ R)
    (hB : B ≤ (N + 2) ^ ((2 + e) * ((n + n) * (n + n) * ((n + n) * (n + n))))) : c * B + 1 ≤ (N + 2) ^ iteratedTower 99 R' ∧
      (w + 1) * (iteratedTower (z + 40) (R + (4 * (n * n) + 1) * 2 + 1 + z + Q) * (i ^ x * (c * B))) + 1 ≤ (N + 2) ^ iteratedTower 99 R' := by
  subst hz
  have A : ∀ {a}, a ≤ R → Le 0 R' a := fun a => .subInProof_2 (a.trans h)
  have n0 : Le 0 R' 0 := .ackBound
  have n1 : Le 0 R' 1 := .ackBound
  have n2Impl : Le 0 R' 2 := .ackBound
  have powBoundInProof_3 : Le 0 R' 4 := .ackBound
  have ofRealIdentity : Le 2 R' x := (ad (evalGtIdentity (A hr) (A hr)) n1).lamInProof_2 hx
  have cg : Le 6 R' c := ((evalGtIdentity (A hi).primrecGtFactorial (evalIdentity_4 (evalGtIdentity powBoundInProof_3 (A hM)) (evalGtIdentity ofRealIdentity (A hi)))).lamInProof_2 hc).mono (by norm_num)
  have c2 := ad (A hn) (A hn)
  have ce : Le 98 R' _ := (evalGtIdentity (ad n2Impl (Le.subInProof_2 (j := 0) he)) (evalGtIdentity (evalGtIdentity c2 c2) (evalGtIdentity c2 c2))).mono (by norm_num)
  have fin : ∀ a, Le 98 R' a → a * B + 1 ≤ (N + 2) ^ iteratedTower 99 R' := fun a h =>
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ hB)).trans ((finrankEqSubmodule _ _ _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (h.add ce hR)))
  have toXInProof : Le 60 R' _ := (finiteDimensionalEqFinrank (0 + 40) (ad (ad (ad (ad (A le_rfl) (evalGtIdentity (ad (evalGtIdentity powBoundInProof_3 (evalGtIdentity (A hn) (A hn))) n1) n2Impl)) n1) n0)
    (Le.subInProof_2 (j := 0) hQ))).mono (by norm_num)
  generalize iteratedTower (0 + 40) _ = K at toXInProof ⊢
  refine ⟨fin _ (cg.mono (by norm_num)), le_of_eq_of_le ?_
    (fin _ ((evalGtIdentity (ad (A hw) n1) (evalGtIdentity toXInProof (evalGtIdentity (evalIdentity_4 (A hi) ofRealIdentity) cg))).mono (by norm_num)))⟩
  ring

theorem subringMono_2 (f : SiegelOptimalBounds.subgroupRingAut) (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (b : MvPolynomialSubringCondition_2) (finrankIdentity_2 : SiegelModularVarieties.N.ArithmeticActionPolynomialIdentity) (idealIdentity : SubringSubCondition_2) (cn : SubringMvPolynomialCondition_5) (al : ProofCondition) (ms : SubringSpecCondition_2) :
    SubringConditionNcardCondition := fun g M lv r 𝔲 D R finiteTypeEqSpec N => by
  have addLePow_2 : subringInProof 6 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨finiteTypeEqSpec, f1, f2, -⟩ := finiteTypeEqSpec
  have hg := (idealIdentity g M addLePow_2).good
  obtain ⟨m1, prodEqMul⟩ := (idealIdentity g M addLePow_2).pure.1.1.le
  have hR : ContainsSpecialLinearImpl R := lv.arithmeticAllDegreesForm_3.mono (m1.trans finiteTypeEqSpec.1)
  obtain ⟨e, e1, ms⟩ := ms g M addLePow_2 r R finiteTypeEqSpec
  obtain ⟨Γ, g1, hΓ⟩ := (basicInProof G l b).baseVarMemSubgroup (g := g) (r := r) lv.1 (dvd_trans ⟨2, rfl⟩ hg.maxIdentity.2.1)
  have hs := al g M addLePow_2 r 𝔲 D
  have nu := fun w (hw : w ≤ R) => topEqLam (i := Fintype.card (toLexInProof g M)) (x := Fintype.card (Ox r)) (hR.E 29) (SiegelOptimalBounds.rBound 29 R)
    (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (show 9 ≤ 29 by norm_num) R) finiteTypeEqSpec.2 (m1.trans finiteTypeEqSpec.1) (by simpa [two_mul] using prodEqMul.trans finiteTypeEqSpec.1)
    ((Nat.le_add_left _ _).trans finiteTypeEqSpec.2) (by
      rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) e1
    (g1.trans_eq (by rw [Fintype.card_prod])) Fintype.card_empty hw (boxLePow (g + r) N e)
  have up : (N + 2) ^ iteratedTower 99 (E 29 R) ≤ (N + 2) ^ E 30 R :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (SiegelOptimalBounds.polynomialIdentity_2 (k := 29) hR fun _ => le_rfl)
  refine ⟨(ncardLeCard G l b finrankIdentity_2 hg ms hΓ D N).trans ((Nat.le_succ _).trans ((nu 0 R.zero_le).1.trans up)), fun S h1 h2 c => ?_⟩
  have mvPolynomialInProof_9 := (hs.sub S h1).1
  obtain ⟨P, p1, ⟨⟨k, p2, p3Impl⟩, -⟩, primrecGtPair⟩ := pNeAlgebraicNumbers f D.model hs (isAlgebraicMvPolynomial lv.1) h1 rfl
    (cardBox G l b finrankIdentity_2 hg ms hΓ D (cardEmpty cn addLePow_2 finiteTypeEqSpec _) (fun i => (f2 i).trans le_self_add) le_add_self mvPolynomialInProof_9.1 h2) c
  rw [Fintype.card_fun (α := Ox r)] at p2
  exact ⟨P, p1, ⟨⟨k, p2.trans ((nu _ ((SiegelOptimalBounds.SubmoduleCondition_4.dimBound f D.model mvPolynomialInProof_9).trans ((Fintype.card_fin _).trans_le f1))).2.trans up),
    p3Impl⟩, fun _ => trivial⟩, primrecGtPair⟩

end MixedSiegelBounds.S
