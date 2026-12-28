%{
open Term
open Helper

let binder_names ~pos t =
  let rec aux acc = function
    | Var x -> x :: acc
    | Meta _ -> "_" :: acc
    | App (t, _, Var x) -> aux (x :: acc) t
    | _ -> failwith @@ Printf.sprintf "%s: binder expected" (Pos.to_string pos)
  in
  aux [] t

let meta ~pos = mk ~pos @@ Meta (`Fresh (Some pos))
%}

%token COLON CCOLON EQ LPAR RPAR LRPAR LACC RACC LANGLE RANGLE DBAR BAR COMMA LET IN POSTULATE ABSTRACT PRIVATE LOCAL META HOLE N EOF
%token TYPE LARGETYPE
%token<int> INT
%token EMPTY
%token UNIT TT
%token FALSE TRUE
%token TO TOL TOR FUN DOT SIGMA TIMES PLUS TENS TENSP
%token FLAT FLATTEN
%token IDEQ REFL
%token<string> INFIX0 INFIX1
%token NAT ZERO SUCC
%token NIL CONS
%token I I0 I1 Iv Iw
%token<string> IDENT
%token OPEN RECORD END
%token<string> IMPORT

%nonassoc DBAR BAR
%nonassoc above_DBAR
%nonassoc below_INT
%nonassoc INT
%nonassoc INFIX0
%nonassoc IDEQ
%right PLUS
%right TIMES
%right TENSP
%right TENS
%left INFIX1
%left Iv Iw

%start main
%type<Term.decls> main
%%

main:
  | items EOF { group_decls $1 }

items:
  | { [] }
  | item { [$1] }
  | N items { $2 }
  | item N items { $1::$3 }

item:
  | x=IDENT c=ccolon a=term { Sig ($loc, qualifiers_of_crispness c, x, a) }
  | q=nonempty_list(qualifier) x=IDENT c=ccolon a=term { Sig ($loc, qualifiers_of_crispness c @ q, x, a) }
  | y=IDENT args=list(pattern) EQ t=term { Clause ($loc, y, args, t) }
  | y=IDENT args=list(pattern) LRPAR { Clause ($loc, y, args, mk ~pos:$loc($3) (IndType_ind (`Empty, []))) }
  | POSTULATE x=IDENT c=ccolon a=term { Decls [Def (x, qualifiers_of_crispness c, Some a, mk ~pos:$loc @@ Opaque None)] }
  | m=IMPORT { Decls [Def (m, [Crisp], None, mk ~pos:$loc @@ Import m)] }
  | OPEN m=IMPORT { Decls [Def (m, [Crisp], None, mk ~pos:$loc(m) @@ Import m); Open (mk ~pos:$loc(m) @@ Var m)] }
  | OPEN t=term { Decls [Open t] }

atom:
  | TYPE %prec below_INT { mk ~pos:$loc @@ Type Level.zero }
  | LARGETYPE { mk ~pos:$loc @@ Type (Level.of_int 1) }
  | TYPE n=INT { mk ~pos:$loc @@ Type (Level.of_int n) }
  | EMPTY { mk ~pos:$loc @@ IndType (`Empty, []) }
  | UNIT { mk ~pos:$loc @@ IndType (`Unit, []) }
  | TT { mk ~pos:$loc @@ IndTerm (`Unit, []) }
  | FALSE { mk ~pos:$loc @@ IndTerm (`Bool false, []) }
  | TRUE { mk ~pos:$loc @@ IndTerm (`Bool true, []) }
  | IDENT { mk ~pos:$loc @@ Var $1 }
  | REFL { mk ~pos:$loc @@ Refl (meta ~pos:$loc) }
  | HOLE { mk ~pos:$loc @@ Hole $loc }
  | META { meta ~pos:$loc }
  | NAT { mk ~pos:$loc @@ IndType (`Nat, []) }
  | ZERO { mk ~pos:$loc @@ IndTerm (`Zero, []) }
  | n=INT { nat ~pos:$loc n }
  | SUCC { mk ~pos:$loc @@ Var "succ" }
  | NIL { mk ~pos:$loc @@ IndTerm (`Nil, []) }
  | CONS { mk ~pos:$loc @@ Var "cons" }
  | I { mk ~pos:$loc @@ I }
  | I0 { mk ~pos:$loc @@ I0 }
  | I1 { mk ~pos:$loc @@ I1 }
  | LPAR t=term RPAR { t }
  | RECORD l=items END { mk ~pos:$loc @@ RecordDecls (group_decls l) }
  | LANGLE t=term RANGLE { app ~pos:$loc (mk ~pos:$loc($1) @@ Var "type") t }
  | DBAR t=term DBAR { app ~pos:$loc (mk ~pos:$loc($1) @@ Var "trunc") t }
  | BAR t=term BAR { app ~pos:$loc (mk ~pos:$loc($1) @@ Var "unit") t }
  | t=atom DOT x=IDENT { mk ~pos:$loc @@ RecordField (t, x) }

prefix_term:
  | atom { $1 }
  | FLAT t=prefix_term { mk ~pos:$loc @@ Flat t }
  | FLATTEN t=prefix_term { mk ~pos:$loc @@ Flatten t }

app_term:
  | prefix_term { $1 }
  | t=app_term u=prefix_term { app ~pos:$loc t u }
  | t=app_term LACC u=term RACC { app ~pos:$loc ~icit:Implicit t u }

prod_term:
  /* a DBAR (resp. BAR) after an application closes ‖ … ‖ (resp. | … |) instead of starting an argument, so ‖ … ‖ and | … | need parentheses as arguments */
  | app_term %prec above_DBAR { $1 }
  | a=prod_term TENS b=prod_term { mk ~pos:$loc @@ Tens (a, b) }
  | a=prod_term TENSP b=prod_term { mk ~pos:$loc @@ TensPair (a, b) }
  | a=prod_term TIMES b=prod_term { mk ~pos:$loc @@ Sigma ("_", a, b) }
  | a=prod_term PLUS b=prod_term { mk ~pos:$loc @@ apps (mk ~pos:$loc($2) @@ Var "add") [a; b] }
  | t=prod_term IDEQ u=prod_term { mk ~pos:$loc @@ Eq (meta ~pos:$loc, t, u) }
  | t=prod_term IDEQ LACC a=term RACC u=prod_term %prec IDEQ { mk ~pos:$loc @@ Eq (a, t, u) }
  | t=prod_term op=INFIX0 u=prod_term { mk ~pos:$loc @@ apps (mk ~pos:$loc(op) @@ Var op) [t; u] }
  | t=prod_term op=INFIX1 u=prod_term { mk ~pos:$loc @@ apps (mk ~pos:$loc(op) @@ Var op) [t; u] }
  | i=prod_term Iv j=prod_term { mk ~pos:$loc @@ Iv (i, j) }
  | i=prod_term Iw j=prod_term { mk ~pos:$loc @@ Iw (i, j) }

fun_term:
  | prod_term { $1 }
  | a=prod_term TO b=fun_term { mk ~pos:$loc @@ Pi (Explicit, Normal, "_", a, b) }
  | a=prod_term s=arrowlr b=fun_term { mk ~pos:$loc @@ Arr (s, "_", a, b) }
  | a=nonempty_list(binder_group) TO b=fun_term { pis ~pos:$loc a b }
  | a=nonempty_list(binder_group) s=arrowlr b=fun_term { arrs ~pos:$loc s a b }
  | SIGMA LPAR x=IDENT COLON a=term RPAR DOT b=fun_term { mk ~pos:$loc @@ Sigma (x, a, b) }
  | FUN x=nonempty_list(pattern) to_dot t=fun_term { abss_pattern ~pos:$loc x t }
  | LET x=IDENT c=ccolon a=term EQ t=term IN u=fun_term { mk ~pos:$loc @@ Let (qualifiers_of_crispness c, x, a, t, u) }
  /* | LET x=pattern EQ t=term IN u=term { app (abs_pattern x u) t } */

term:
  | t=fun_term { t }
  | t=fun_term COMMA u=term { mk ~pos:$loc @@ Pair (t, u) }

pattern:
  | x=identm { `Var (Explicit,x) }
  | LACC x=identm RACC { `Var (Implicit,x) }
  | TT { `Unit }
  | LPAR x=identm COMMA y=identm RPAR { `Pair (x,y) }
  | LPAR x=identm TENSP y=identm RPAR { `Tens (x,y) }
  | FLATTEN x=identm { `Flatten x }
  | REFL { `Refl }
  | FALSE { `Bool false }
  | TRUE { `Bool true }
  | ZERO { `Nat None }
  | n=INT { if n <> 0 then failwith (Printf.sprintf "%s: only 0 is allowed as a numeral pattern" (Pos.to_string $loc)); `Nat None }
  | LPAR SUCC x=identm RPAR { `Nat (Some x) }
  | NIL { `List None }
  | LPAR CONS x=identm l=identm RPAR { `List (Some (x, l)) }

qualifier:
  | q=qualifier_kw option(N) { q }
qualifier_kw:
  | ABSTRACT { Abstract }
  | PRIVATE { Private }
  | LOCAL { Local }

identm:
  | IDENT { $1 }
  | META { "_" }

binder_group:
  | LPAR t=term c=ccolon a=term RPAR { Explicit,c,binder_names ~pos:$loc(t) t,a }
  | LACC x=nonempty_list(IDENT) c=ccolon a=term RACC { Implicit,c,x,a }

arrowlr:
  | TOL { Left }
  | TOR { Right }

ccolon:
  | COLON { Normal }
  | CCOLON { Crisp }

to_dot:
  | TO | DOT { () }
