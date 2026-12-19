-- trureturing-ref: 7d0e50a2d797b4dcaffdfbccd9e070a7b7c50718
import Target
import D5.S3.Combinatorics.Poset.PreorderPolytope.VertexPosetBijection

open ClarkeDavisHigashitani

private def upPoset {n : ℕ} (p : Remark44.Poset n) : RemarkPoset n where
  Carrier := p.Carrier
  order := p.order
  finite := p.finite
  grading := {
    minimum := p.ranks.minimum
    minimum_le := p.ranks.minimum_le
    rank := p.ranks.rank
    rank_from_chains := p.ranks.rank_from_chains
    rank_le := p.ranks.rank_le
    two_at_rank := p.ranks.two_at_rank }

private def downPoset {n : ℕ} (p : RemarkPoset n) : Remark44.Poset n where
  Carrier := p.Carrier
  order := p.order
  finite := p.finite
  ranks := {
    minimum := p.grading.minimum
    minimum_le := p.grading.minimum_le
    rank := p.grading.rank
    rank_from_chains := p.grading.rank_from_chains
    rank_le := p.grading.rank_le
    two_at_rank := p.grading.two_at_rank }

private def classesEquiv (n : ℕ) :
    Remark44.Classes n ≃ Quotient (RemarkPoset.orderIsoSetoid n) where
  toFun := Quotient.map upPoset (fun {p q} h =>
    show Nonempty ((upPoset p).Carrier ≃o (upPoset q).Carrier) from h)
  invFun := Quotient.map downPoset (fun {p q} h =>
    show Nonempty ((downPoset p).Carrier ≃o (downPoset q).Carrier) from h)
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro p
    apply Quotient.sound
    exact ⟨OrderIso.refl p.Carrier⟩
  right_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro p
    apply Quotient.sound
    exact ⟨OrderIso.refl p.Carrier⟩

private def markOfSymbol : Symbol → Remark44.Mark
  | .B => .blank
  | .U => .upper
  | .L => .lower
  | .X => .both
  | .D => .diagonal

private def symbolOfMark : Remark44.Mark → Symbol
  | .blank => .B
  | .upper => .U
  | .lower => .L
  | .both => .X
  | .diagonal => .D

private theorem marks_roundtrip (w : List Remark44.Mark) :
    (w.map symbolOfMark).map markOfSymbol = w := by
  induction w with
  | nil => rfl
  | cons m ms ih => cases m <;> simp [symbolOfMark, markOfSymbol, ih]

private def letterOfSymbol : Symbol → Letter
  | .B => .B
  | .U => .U
  | .L => .L
  | .X => .X
  | .D => .D

private def markOfLetter : Letter → Remark44.Mark
  | .B => .blank
  | .U => .upper
  | .L => .lower
  | .X => .both
  | .D => .diagonal

private def stateBit : State → Bool
  | .S => false
  | .A => true

private theorem accept_marks (b : Bool) (w : List Symbol) :
    Remark44.Accept b (w.map markOfSymbol) ↔ Accept b w := by
  induction w generalizing b with
  | nil => rfl
  | cons c w ih =>
    cases c <;> simp [markOfSymbol, Remark44.Accept, Accept, ih]

private theorem accept_letters (s : State) (w : List Symbol) :
    wordAccepted s (w.map letterOfSymbol) ↔ Accept (stateBit s) w := by
  induction w generalizing s with
  | nil => cases s <;> simp [wordAccepted, Accept, stateBit]
  | cons c w ih =>
    cases c <;> cases s <;> simp [letterOfSymbol, wordAccepted, Accept, stateBit, ih]

private def markWord {n : ℕ} (w : Words n) : List Remark44.Mark := w.val.map markOfSymbol

private theorem markWord_length {n : ℕ} (w : Words n) : (markWord w).length = n := by
  simpa [markWord] using w.property.1

private def letterWord {n : ℕ} (w : Words n) : TerminalWords n :=
  ⟨w.val.map letterOfSymbol, by simpa using w.property.1, (accept_letters .S _).2 w.property.2⟩

private theorem letterWord_marks {n : ℕ} (w : Words n) :
    (letterWord w).val.map markOfLetter = markWord w := by
  change (w.val.map letterOfSymbol).map markOfLetter = w.val.map markOfSymbol
  have h : markOfLetter ∘ letterOfSymbol = markOfSymbol := by
    funext c
    cases c <;> rfl
  rw [List.map_map, h]

private def localMove {n : ℕ} : Move n → Remark44.Move n
  | .U i => .upper i
  | .L i => .lower i
  | .M i => .diagonal i

private theorem same_decodeTagged {n : ℕ} (waiting : List (Fin n))
    (xs : List (Fin n × Symbol)) :
    Remark44.decodeTagged waiting (xs.map (Prod.map id markOfSymbol)) =
      (decodeTagged waiting xs).map localMove := by
  induction xs generalizing waiting with
  | nil => simp [Remark44.decodeTagged, decodeTagged, List.map_map, Function.comp_def, localMove]
  | cons hd xs ih =>
    obtain ⟨i, c⟩ := hd
    cases c <;>
      simp [Remark44.decodeTagged, decodeTagged, Prod.map, markOfSymbol, ih,
        localMove, List.map_map, Function.comp_def]

private theorem same_rowVector {n : ℕ} (u l : ℕ) (ms : List (Move n)) :
    Remark44.rowVector u l (ms.map localMove) = rowVector u l ms := by
  induction ms generalizing u l with
  | nil => rfl
  | cons m ms ih =>
    have he : (localMove m).endpoint = m.endpoint := by cases m <;> rfl
    have hn : (localMove m).next u l = m.next u l := by cases m <;> rfl
    have hw : (localMove m).weight u l = m.weight u l := by cases m <;> rfl
    simp only [List.map_cons, Remark44.rowVector, rowVector, he, hn, hw, ih]

private theorem same_vertexOfWord {n : ℕ} (w : Words n) :
    Remark44.vertexOfWord (markWord w) (markWord_length w) = (decodeVertex w).val := by
  have htag :
      (List.ofFn fun i : Fin n => (i, (markWord w).get (i.cast (markWord_length w).symm))) =
        (tagged (wordAt w)).map (Prod.map id markOfSymbol) := by
    simp [tagged, wordAt, markWord, List.map_ofFn, Function.comp_def, Prod.map]
    rfl
  change Remark44.vertexOfWord (markWord w) (markWord_length w) =
    rowVector 0 0 (decodeTagged [] (tagged (wordAt w)))
  rw [Remark44.vertexOfWord, htag, same_decodeTagged, same_rowVector]

private theorem word_poset {n : ℕ} (w : Words n) :
    vertexToPoset (decodeVertex w) = wordsRemarkPosetsEquiv n (letterWord w) := by
  unfold vertexToPoset
  rw [show vertexWordEquiv n (decodeVertex w) = w from encode_decodeVertex w]
  exact congrArg (wordsRemarkPosetsEquiv n) (Subtype.ext rfl)

private def pathDigits {s : State} {n : ℕ} : PosetPath s n → List ℕ
  | .nil => []
  | .zero p => 0 :: pathDigits p
  | .one p => 1 :: pathDigits p
  | .two p => 2 :: pathDigits p
  | .three p => 3 :: pathDigits p
  | .four p => 4 :: pathDigits p
  | .five p => 5 :: pathDigits p

private theorem pathDigits_fromA {n : ℕ} (p : PosetPath .S n) :
    pathDigits p.fromA = pathDigits p := by
  cases p <;> rfl

private theorem digits_of_decode {s : State} {n : ℕ} (w : ColumnPath s n) :
    pathDigits (decode w) = Remark44.digits (stateBit s) (w.letters.map markOfLetter) := by
  induction w with
  | nil => rfl
  | @B s _ w ih =>
    cases s <;>
      simp [decode, pathDigits, ColumnPath.letters, markOfLetter, Remark44.digits, stateBit, ih]
  | @U _ s w ih =>
    cases s <;>
      simp [decode, pathDigits, pathDigits_fromA, ColumnPath.letters, markOfLetter,
        Remark44.digits, stateBit, ih]
  | @L _ s w ih =>
    cases s <;>
      simp [decode, pathDigits, ColumnPath.letters, markOfLetter, Remark44.digits, stateBit, ih]
  | @X _ s w ih =>
    cases s <;>
      simp [decode, pathDigits, pathDigits_fromA, ColumnPath.letters, markOfLetter,
        Remark44.digits, stateBit, ih]
  | D w ih =>
    simp [decode, pathDigits, pathDigits_fromA, ColumnPath.letters, markOfLetter,
      Remark44.digits, stateBit, ih]

private def columnCode : Column → ℕ
  | .zero => 1
  | .one => 2
  | .full => 3

private def coverCode (c : Cover) : Remark44.CoverMatrix :=
  (columnCode c.1, columnCode c.2)

private def coverCodes {n : ℕ} : CoverDiagram n → List Remark44.CoverMatrix
  | .nil => []
  | .cons c d => coverCode c :: coverCodes d

private theorem codes_of_path {s : State} {n : ℕ} (p : PosetPath s n) :
    coverCodes p.toDiagram = Remark44.coverMatrices (stateBit s) (pathDigits p) := by
  induction n generalizing s with
  | zero => cases p; rfl
  | succ n ih =>
    obtain ⟨t, e, rest, rfl⟩ :
        ∃ (t : State) (e : Transition s t) (rest : PosetPath t n), e.prepend rest = p :=
      ⟨p.first.1, p.first.2.1, p.first.2.2, p.prepend_first⟩
    rw [PosetPath.toDiagram_prepend]
    cases e <;>
      simp [coverCodes, coverCode, columnCode, Transition.cover, Transition.prepend,
        pathDigits, Remark44.coverMatrices, Remark44.matrix, stateBit, ih]

private theorem codes_atRank {n : ℕ} (d : CoverDiagram n) (i : Fin n) :
    (coverCodes d)[i.val]? = some (coverCode (d.atRank i)) := by
  induction d with
  | nil => exact i.elim0
  | cons c d ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [coverCodes, CoverDiagram.atRank]
    · simpa [coverCodes, CoverDiagram.atRank] using ih j

private theorem cover_membership (c : Cover) (a b : Bool) :
    Remark44.HasPredecessor (coverCode c) a b ↔ a ∈ (c.column b).vertices := by
  obtain ⟨l, r⟩ := c
  cases l <;> cases r <;> cases a <;> cases b <;>
    simp [Remark44.HasPredecessor, coverCode, columnCode, Cover.column, Column.vertices]

private theorem edge_codes {n : ℕ} (d : CoverDiagram n) (v w : Vertex n) :
    Remark44.HasEdge (coverCodes d) v w ↔ Vertex.Edge d v w := by
  cases w with
  | none => cases v <;> rfl
  | some w =>
    obtain ⟨j, b⟩ := w
    cases v with
    | none =>
      change j.val = 0 ↔ j = 0
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    | some v =>
      obtain ⟨i, a⟩ := v
      change (j.val = i.val + 1 ∧
        Remark44.HasPredecessor (((coverCodes d)[i.val]?).getD (0, 0)) a b) ↔
        ∃ k : Fin n, k.castSucc = i ∧ k.succ = j ∧ a ∈ ((d.atRank k).column b).vertices
      constructor
      · rintro ⟨hr, hm⟩
        let k : Fin n := ⟨i.val, by have := j.isLt; omega⟩
        have hk : (coverCodes d)[i.val]? = some (coverCode (d.atRank k)) := codes_atRank d k
        rw [hk] at hm
        exact ⟨k, Fin.ext rfl, Fin.ext hr.symm, (cover_membership _ a b).mp hm⟩
      · rintro ⟨k, rfl, rfl, hm⟩
        refine ⟨rfl, ?_⟩
        change Remark44.HasPredecessor (((coverCodes d)[k.val]?).getD (0, 0)) a b
        rw [codes_atRank d k]
        exact (cover_membership _ a b).mpr hm

private theorem realizes_codes {n : ℕ} (d : CoverDiagram n) (p : Remark44.Poset n) :
    Quotient.mk (RemarkPoset.orderIsoSetoid n) (RemarkPoset.fromDiagram d) =
        classesEquiv n (Quotient.mk (Remark44.orderIsoSetoid n) p) ↔
      Remark44.Realizes (coverCodes d) p := by
  let _ : Finite p.Carrier := p.finite
  change Quotient.mk (RemarkPoset.orderIsoSetoid n) (RemarkPoset.fromDiagram d) =
    Quotient.mk (RemarkPoset.orderIsoSetoid n) (upPoset p) ↔ _
  constructor
  · intro h
    obtain ⟨e⟩ : Nonempty (DiagramOrder d ≃o p.Carrier) := Quotient.exact h
    refine ⟨(DiagramOrder.labeled d).trans e.toEquiv, ?_, ?_, ?_⟩
    · change e (⊥ : DiagramOrder d) = p.ranks.minimum
      apply le_antisymm _ (p.ranks.minimum_le _)
      calc
        e (⊥ : DiagramOrder d) ≤ e (e.symm p.ranks.minimum) := e.monotone bot_le
        _ = p.ranks.minimum := e.apply_symm_apply _
    · intro i b
      exact (DiagramOrder.remarkRanks d).rank_iso (upPoset p).grading e
        ⟨some (i, b)⟩
    · intro v w
      exact (edge_codes d v w).trans
        (DiagramOrder.covBy_iff_edge.symm.trans (apply_covBy_apply_iff e).symm)
  · rintro ⟨labels, _, _, hc⟩
    apply Quotient.sound
    refine ⟨orderIsoOfCovers ((DiagramOrder.labeled d).symm.trans labels) ?_⟩
    intro v w
    exact (hc v.vertex w.vertex).symm.trans
      ((edge_codes d v.vertex w.vertex).trans DiagramOrder.covBy_iff_edge.symm)

private theorem word_graph {n : ℕ} (w : Words n) (p : Remark44.Poset n) :
    vertexToPoset (decodeVertex w) = classesEquiv n (Quotient.mk (Remark44.orderIsoSetoid n) p) ↔
      Remark44.Realizes (Remark44.coverMatrices false (Remark44.digits false (markWord w))) p := by
  rw [word_poset]
  let cw := (ColumnPath.wordEquiv n).symm (letterWord w)
  let path : PosetPath .S n := decode cw
  have hw : cw.letters = (letterWord w).val :=
    congrArg (fun t : TerminalWords n => t.val) ((ColumnPath.wordEquiv n).apply_symm_apply _)
  have hc := codes_of_path path
  rw [show pathDigits path = Remark44.digits false (cw.letters.map markOfLetter)
      from digits_of_decode cw, hw, letterWord_marks] at hc
  change (coverCodes path.toDiagram) =
    Remark44.coverMatrices false (Remark44.digits false (markWord w)) at hc
  rw [← hc]
  change Quotient.mk (RemarkPoset.orderIsoSetoid n) (RemarkPoset.fromDiagram path.toDiagram) =
    classesEquiv n (Quotient.mk (Remark44.orderIsoSetoid n) p) ↔ _
  exact realizes_codes path.toDiagram p

private theorem vertexOfWord_congr {n : ℕ} {w z : List Remark44.Mark}
    (he : w = z) (hw : w.length = n) (hz : z.length = n) :
    Remark44.vertexOfWord w hw = Remark44.vertexOfWord z hz := by
  cases he
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  -- The real extreme-point subtypes are definitionally equal.
  let e : Remark44.Vertices n ≃ Remark44.Classes n :=
    (vertexPosetEquiv n).trans (classesEquiv n).symm
  refine ⟨e, e.symm, e.left_inv, e.right_inv, ?_⟩
  intro x q
  refine Quotient.inductionOn q ?_
  intro p
  change (classesEquiv n).symm (vertexToPoset x) = Quotient.mk (Remark44.orderIsoSetoid n) p ↔
    Remark44.Relates x (Quotient.mk (Remark44.orderIsoSetoid n) p)
  constructor
  · intro h
    let w : Words n := encodeVertex x
    have hx : decodeVertex w = x := decode_encodeVertex x
    refine ⟨markWord w, markWord_length w, p, (accept_marks false _).mpr w.property.2, ?_, ?_, rfl⟩
    · exact (congrArg Subtype.val hx).symm.trans (same_vertexOfWord w).symm
    · apply (word_graph w p).mp
      rw [hx]
      simpa only [Equiv.apply_symm_apply] using congrArg (classesEquiv n) h
  · rintro ⟨word, hlen, p', hacc, hx, hp', hq⟩
    have hm := marks_roundtrip word
    have ha := (accept_marks false (word.map symbolOfMark)).mp (by rwa [hm])
    let w : Words n := ⟨word.map symbolOfMark, by simpa using hlen, ha⟩
    have hmw : markWord w = word := hm
    have hv : decodeVertex w = x := Subtype.ext
      ((same_vertexOfWord w).symm.trans ((vertexOfWord_congr hmw _ _).trans hx.symm))
    have hgraph : vertexToPoset (decodeVertex w) =
        classesEquiv n (Quotient.mk (Remark44.orderIsoSetoid n) p') :=
      (word_graph w p').mpr (by rw [hmw]; exact hp')
    apply (classesEquiv n).injective
    calc
      classesEquiv n ((classesEquiv n).symm (vertexToPoset x)) =
          vertexToPoset x := (classesEquiv n).apply_symm_apply _
      _ = vertexToPoset (decodeVertex w) := congrArg (@vertexToPoset n) hv.symm
      _ = classesEquiv n (Quotient.mk (Remark44.orderIsoSetoid n) p') := hgraph
      _ = classesEquiv n (Quotient.mk (Remark44.orderIsoSetoid n) p) :=
        congrArg (classesEquiv n) hq
