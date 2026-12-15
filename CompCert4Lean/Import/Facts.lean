import CFrontend

/-!
# The `asm` labels on declarations

WORKAROUND for kim-em/lean-c-frontend#102. CompCert's parser rejects an
`asm` label on a declaration (`int x __asm__("y")`), but the AST has only
the symbol an entity ends up with (`GlobalVar.symbol`), not whether a
declaration wrote a label, which may be the C name itself or name another
entity's symbol. So this file scans the parse tree for the labels; it is the
only thing the translator reads from it.

Only declarations can have a label: those at file scope and those among a
body's statements. Expressions are not scanned, since the only declarations
in them, those of statement expressions, are rejected by the profile.
-/

namespace CompCert4Lean.Import

open CFrontend.Syntax

/-- An `asm` label on a declarator. -/
structure AsmLabel where
  /-- The declared identifier. -/
  name : String
  /-- The label's text. -/
  label : String

/-- The text of a string literal, for a diagnostic. -/
def strLitText (s : StrLit) : String :=
  String.ofList (s.elems.toList.map fun
    | .unit v | .codePoint v => Char.ofNat v)

mutual
partial def declaratorName : Declarator → String
  | .mk _ d => directName d

partial def directName : DirectDecl → String
  | .name _ n _ => n
  | .abstract => ""
  | .paren _ d => declaratorName d
  | .array _ d .. | .func _ d .. => directName d
end

/-- The labels of a declaration's declarators. -/
def declLabels : Declaration → Array AsmLabel
  | .mk _ _ inits => inits.filterMap fun (.mk _ _ d lbl _ _) =>
      lbl.map fun s => ⟨declaratorName d, strLitText s⟩
  | .staticAssert .. => #[]

/-- The labels of the declarations among a statement's sub-statements. -/
partial def stmtLabels : Stmt → Array AsmLabel
  | .labeled _ _ _ s | .default _ s | .withPragma _ _ s | .case _ _ s | .caseRange _ _ _ s
  | .switch _ _ s | .while _ _ s | .doWhile _ s _ => stmtLabels s
  | .compound _ items => items.flatMap fun
      | .decl d => declLabels d
      | .stmt s => stmtLabels s
  | .if _ _ a b => stmtLabels a ++ (b.map stmtLabels).getD #[]
  | .for _ i _ _ b => (match i with | .decl d => declLabels d | _ => #[]) ++ stmtLabels b
  | _ => #[]

/-- The `asm` labels on the declarations of a translation unit, in source order. -/
def asmLabels (tu : TranslationUnit) : Array AsmLabel :=
  tu.decls.flatMap fun
    | .func f => stmtLabels f.body
    | .decl d => declLabels d
    | _ => #[]

end CompCert4Lean.Import
