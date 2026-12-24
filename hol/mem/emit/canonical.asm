; canonical.fahr, compiled by frc
.mem 17371320
.io 65536
.data
.code
    li r11, 0
    li r14, 17371320
    jal r15, F4
    halt r0

F2: ; make
    li r12, 32
    sub r14, r14, r12
    store64 r15, r14, 0
    li r6, 2
    mov r1, r6
    li r2, 8
    li r5, 0
    li r3, 0
    li r4, 1
    jal r15, N45
    store64 r0, r14, 8
    load64 r6, r14, 8
    store64 r6, r14, 16
    mov r1, r6
    jal r15, N47
    eq r3, r0, r11
    bnz r3, L1
    load64 r15, r14, 0
    li r12, 32
    add r14, r14, r12
    jr r15
L1:
    load64 r12, r14, 16
    li r3, 16
    shl r12, r12, r3
    shr r12, r12, r3
    load64 r6, r12, -24
    li r3, 38
    shl r6, r6, r3
    shr r6, r6, r3
    li r13, 1
    slt r4, r6, r13
    bnz r4, L2
    li r6, 1
    load64 r12, r14, 16
    li r3, 16
    shl r12, r12, r3
    shr r12, r12, r3
    store64 r6, r12, 0
L2:
    load64 r15, r14, 0
    li r12, 32
    add r14, r14, r12
    jr r15

F3: ; use
    li r12, 32
    sub r14, r14, r12
    store64 r15, r14, 0
    li r6, 2
    mov r1, r6
    li r2, 8
    li r5, 0
    li r3, 8
    li r4, 0
    jal r15, N45
    mov r6, r0
    store64 r6, r14, 16
    mov r1, r6
    jal r15, N47
    eq r3, r0, r11
    bnz r3, L4
    load64 r15, r14, 0
    li r12, 32
    add r14, r14, r12
    jr r15
L4:
    load64 r12, r14, 16
    li r3, 16
    shl r12, r12, r3
    shr r12, r12, r3
    load64 r6, r12, -24
    li r3, 38
    shl r6, r6, r3
    shr r6, r6, r3
    li r13, 1
    slt r4, r6, r13
    bnz r4, L5
    li r6, 1
    load64 r12, r14, 16
    li r3, 16
    shl r12, r12, r3
    shr r12, r12, r3
    store64 r6, r12, 0
L5:
    load64 r6, r14, 16
    mov r1, r6
    jal r15, N46
    li r1, 8
    jal r15, N51
    li r1, 8
    jal r15, N48
    load64 r15, r14, 0
    li r12, 32
    add r14, r14, r12
    jr r15

F4: ; main
    li r12, 24
    sub r14, r14, r12
    store64 r15, r14, 0
    jal r15, F2
    jal r15, F3
    mov r0, r11
    load64 r15, r14, 0
    li r12, 24
    add r14, r14, r12
    jr r15

N47:
    li r0, 1
    bnz r1, N47a
    jr r15
N47a:
    slt r2, r1, r11
    bnz r2, N47z
    li r2, 48
    shr r3, r1, r2
    bnz r3, N47b
    li r0, 0
    jr r15
N47b:
    li r2, 16
    shl r4, r1, r2
    shr r4, r4, r2
    li r2, 32
    sub r4, r4, r2
    li r2, 593984
    ltu r0, r4, r2
    bnz r0, N47d
    li r0, 64
    load64 r0, r0, 0
    add r0, r0, r2
    ltu r0, r4, r0
    bnz r0, N47e
    jmp N47d
N47e:
    sub r5, r4, r2
    li r2, 31
    and r0, r5, r2
    bnz r0, N47d
    li r2, 5
    shr r5, r5, r2
    li r2, 7
    and r0, r5, r2
    li r2, 3
    shr r5, r5, r2
    li r2, 4160
    add r5, r5, r2
    load8 r5, r5, 0
    shr r5, r5, r0
    li r2, 1
    and r5, r5, r2
    bnz r5, N47f
    jmp N47d
N47f:
    load64 r4, r4, 0
    li r2, 32767
    and r4, r4, r2
    eq r0, r4, r3
    li r2, 1
    xor r0, r0, r2
    jr r15
N47d:
    li r0, 1
N47z:
    jr r15
N48:
    li r0, 616
    store64 r15, r0, 56
    mov r12, r1
N48a:
    load64 r4, r12, 0
    bnz r4, N48b
    li r0, 616
    load64 r15, r0, 56
    jr r15
N48b:
    jal r15, N46b
    jmp N48a
N46:
    li r2, 16
    shl r4, r1, r2
    shr r4, r4, r2
    li r2, 32
    sub r4, r4, r2
N46b:
    load64 r2, r4, 24
    bnz r2, N46c
    jmp N46d
N46c:
    load64 r3, r4, 16
    store64 r3, r2, 0
    bnz r3, N46e
    jmp N46d
N46e:
    store64 r2, r3, 24
N46d:
    store64 r11, r4, 24
    load64 r5, r4, 0
    li r2, 32767
    and r3, r5, r2
    li r2, 1
    add r3, r3, r2
    li r2, 24
    shr r5, r5, r2
    shl r0, r5, r2
    li r2, 65536
    or r0, r0, r2
    li r2, 32767
    eq r1, r3, r2
    bnz r1, N46r
    or r0, r0, r3
    store64 r0, r4, 0
    li r3, 64
    li r0, 72
N46f:
    eq r2, r3, r5
    bnz r2, N46g
    add r3, r3, r3
    li r2, 8
    add r0, r0, r2
    jmp N46f
N46g:
    load64 r2, r0, 0
    store64 r2, r4, 16
    store64 r4, r0, 0
    li r2, 584
    load64 r3, r2, 0
    add r3, r3, r5
    store64 r3, r2, 0
    jr r15
N46r:
    store64 r0, r4, 0
    jr r15
N45:
    li r0, 768
    store64 r5, r0, 0
    li r0, 680
    store64 r11, r0, 0
    slt r0, r1, r11
    bnz r0, N45z
    bnz r2, N45e1
    li r0, 1
    shr r5, r1, r0
    and r0, r1, r0
    add r5, r5, r0
    jmp N45e2
N45e1:
    cmul r5, r1, r2
N45e2:
    li r0, 32
    cadd r5, r5, r0
    slt r0, r5, r11
    bnz r0, N45z
    li r0, 16777216
    ltu r0, r0, r5
    bnz r0, N45z
N45k:
    li r13, 64
    li r12, 72
N45b:
    ltu r0, r13, r5
    bnz r0, N45c
    jmp N45d
N45c:
    add r13, r13, r13
    li r0, 8
    add r12, r12, r0
    jmp N45b
N45d:
    load64 r0, r12, 0
    bnz r0, N45r
    li r2, 64
    load64 r0, r2, 0
    add r0, r0, r13
    li r2, 16777216
    ltu r2, r2, r0
    bnz r2, N45f
    li r2, 64
    store64 r0, r2, 0
    sub r0, r0, r13
    li r2, 593984
    add r0, r0, r2
    li r2, 24
    shl r2, r13, r2
    li r12, 688
    load64 r12, r12, 0
    add r2, r2, r12
    li r12, 1
    add r2, r2, r12
    store64 r2, r0, 0
    store64 r1, r0, 8
    li r2, 593984
    sub r1, r0, r2
    li r2, 5
    shr r1, r1, r2
    li r2, 7
    and r12, r1, r2
    li r2, 1
    shl r12, r2, r12
    li r2, 3
    shr r1, r1, r2
    li r2, 4160
    add r1, r1, r2
    load8 r2, r1, 0
    or r2, r2, r12
    store8 r2, r1, 0
    jmp N45s
N45r:
    load64 r2, r0, 16
    store64 r2, r12, 0
    store64 r1, r0, 8
    li r2, 584
    load64 r12, r2, 0
    sub r12, r12, r13
    store64 r12, r2, 0
    load64 r2, r0, 0
    li r12, 32767
    and r1, r2, r12
    li r12, 24
    shr r2, r2, r12
    shl r2, r2, r12
    or r2, r2, r1
    store64 r2, r0, 0
    li r1, 32
    add r1, r0, r1
    add r2, r0, r13
N45w:
    eq r12, r1, r2
    bnz r12, N45s
    store64 r11, r1, 0
    li r12, 8
    add r1, r1, r12
    jmp N45w
N45s:
    li r2, 768
    load64 r2, r2, 0
    li r12, 26
    shl r2, r2, r12
    load64 r12, r0, 8
    or r12, r12, r2
    store64 r12, r0, 8
    bnz r4, N45g
    jmp N45h
N45g:
    load64 r2, r0, 0
    li r12, 131072
    or r2, r2, r12
    store64 r2, r0, 0
N45h:
    bnz r3, N45i
    store64 r11, r0, 16
    store64 r11, r0, 24
    jmp N45j
N45i:
    load64 r2, r3, 0
    store64 r2, r0, 16
    store64 r3, r0, 24
    store64 r0, r3, 0
    bnz r2, N45l
    jmp N45j
N45l:
    li r12, 16
    add r12, r0, r12
    store64 r12, r2, 24
N45j:
    load64 r2, r0, 0
    li r12, 32767
    and r2, r2, r12
    li r12, 48
    shl r2, r2, r12
    li r12, 32
    add r0, r0, r12
    or r0, r0, r2
    jr r15
N45z:
    li r0, 1
    li r2, 63
    shl r0, r0, r2
    jr r15
N45f:
    li r0, 616
    store64 r1, r0, 0
    store64 r3, r0, 8
    store64 r4, r0, 16
    store64 r5, r0, 24
    li r0, 8
    add r1, r12, r0
    add r3, r13, r13
N45sa:
    li r0, 16777216
    ltu r0, r0, r3
    bnz r0, N45sn
    load64 r0, r1, 0
    bnz r0, N45sb
    li r2, 8
    add r1, r1, r2
    add r3, r3, r3
    jmp N45sa
N45sb:
    load64 r2, r0, 16
    store64 r2, r1, 0
N45sc:
    eq r2, r3, r13
    bnz r2, N45sd
    li r2, 1
    shr r3, r3, r2
    li r2, 8
    sub r1, r1, r2
    add r2, r0, r3
    li r4, 24
    shl r4, r3, r4
    li r5, 65537
    or r4, r4, r5
    store64 r4, r2, 0
    store64 r11, r2, 8
    store64 r11, r2, 24
    load64 r4, r1, 0
    store64 r4, r2, 16
    store64 r2, r1, 0
    li r4, 593984
    sub r4, r2, r4
    li r5, 5
    shr r4, r4, r5
    li r5, 7
    and r2, r4, r5
    li r5, 3
    shr r4, r4, r5
    li r5, 4160
    add r4, r4, r5
    li r5, 1
    shl r2, r5, r2
    load8 r5, r4, 0
    or r5, r5, r2
    store8 r5, r4, 0
    jmp N45sc
N45sd:
    load64 r2, r0, 0
    li r4, 32767
    and r2, r2, r4
    li r4, 24
    shl r4, r13, r4
    or r2, r2, r4
    li r4, 65536
    or r2, r2, r4
    store64 r2, r0, 0
    load64 r2, r12, 0
    store64 r2, r0, 16
    store64 r0, r12, 0
    li r0, 616
    load64 r1, r0, 0
    load64 r3, r0, 8
    load64 r4, r0, 16
    load64 r5, r0, 24
    jmp N45d
N45sn:
    li r0, 616
    load64 r1, r0, 0
    load64 r3, r0, 8
    load64 r4, r0, 16
    load64 r5, r0, 24
N45m:
    li r0, 680
    load64 r2, r0, 0
    bnz r2, N45z
    li r2, 1
    store64 r2, r0, 0
    li r0, 616
    store64 r15, r0, 48
    li r0, 696
    store64 r6, r0, 0
    store64 r7, r0, 8
    store64 r8, r0, 16
    store64 r9, r0, 24
    store64 r10, r0, 32
    bnz r4, N45mg
    jmp N45mc
N45mg:
    li r0, 592
    load64 r2, r0, 0
    li r3, 1
    add r2, r2, r3
    store64 r2, r0, 0
    li r0, 600
    store64 r11, r0, 0
    li r0, 608
    store64 r11, r0, 0
    li r6, 0
    li r7, 64
    jal r10, N45x

    mov r6, r14
    li r7, 17371320
    jal r10, N45x
    li r8, 593984
    li r0, 64
    load64 r9, r0, 0
    add r9, r9, r8
N45n:
    ltu r0, r8, r9
    bnz r0, N45o
    jmp N45p
N45o:
    load64 r5, r8, 0
    li r0, 24
    shr r4, r5, r0
    add r4, r4, r8
    li r0, 196608
    and r0, r5, r0
    bnz r0, N45q
    li r0, 32
    add r6, r8, r0
    mov r7, r4
    mov r8, r4
    jal r10, N45x
    jmp N45n
N45q:
    mov r8, r4
    jmp N45n
N45p:
    jal r10, N45u
    li r0, 608
    load64 r2, r0, 0
    bnz r2, N45v
    jmp N45y
N45v:
    store64 r11, r0, 0
    li r8, 593984
    li r0, 64
    load64 r9, r0, 0
    add r9, r9, r8
N45aa:
    ltu r0, r8, r9
    bnz r0, N45ab
    jmp N45p
N45ab:
    load64 r5, r8, 0
    li r0, 24
    shr r4, r5, r0
    add r4, r4, r8
    li r0, 327680
    and r0, r5, r0
    li r2, 262144
    eq r0, r0, r2
    bnz r0, N45ac
    mov r8, r4
    jmp N45aa
N45ac:
    li r0, 32
    add r6, r8, r0
    mov r7, r4
    mov r8, r4
    jal r10, N45x
    jal r10, N45u
    jmp N45aa
N45y:
    li r8, 593984
    li r0, 64
    load64 r9, r0, 0
    add r9, r9, r8
N45ad:
    ltu r0, r8, r9
    bnz r0, N45ae
    jmp N45af
N45ae:
    load64 r5, r8, 0
    li r0, 24
    shr r6, r5, r0
    add r6, r6, r8
    li r0, 196608
    and r0, r5, r0
    li r2, 131072
    eq r0, r0, r2
    bnz r0, N45ag
    mov r8, r6
    jmp N45ad
N45ag:
    li r0, 262144
    and r2, r5, r0
    bnz r2, N45ah
    mov r4, r8
    mov r8, r6
    jal r15, N46b
    jmp N45ad
N45ah:
    xor r5, r5, r0
    store64 r5, r8, 0
    mov r8, r6
    jmp N45ad
N45af:
N45mc:
    jal r10, N45co
    li r0, 616
    load64 r1, r0, 0
    load64 r3, r0, 8
    load64 r4, r0, 16
    load64 r5, r0, 24
    load64 r15, r0, 48
    li r0, 696
    load64 r6, r0, 0
    load64 r7, r0, 8
    load64 r8, r0, 16
    load64 r9, r0, 24
    load64 r10, r0, 32
    jmp N45k
N45x:
    ltu r0, r6, r7
    bnz r0, N45xa
    jr r10
N45xa:
    load64 r1, r6, 0
    li r0, 8
    add r6, r6, r0
    slt r0, r1, r11
    bnz r0, N45x
    li r2, 48
    shr r3, r1, r2
    bnz r3, N45xb
    jmp N45x
N45xb:
    li r2, 16
    shl r4, r1, r2
    shr r4, r4, r2
    li r2, 32
    sub r4, r4, r2
    li r2, 593984
    ltu r0, r4, r2
    bnz r0, N45x
    li r0, 64
    load64 r0, r0, 0
    add r0, r0, r2
    ltu r0, r4, r0
    bnz r0, N45xc
    jmp N45x
N45xc:
    li r2, 31
    and r0, r4, r2
    bnz r0, N45x
    li r2, 593984
    sub r5, r4, r2
    li r2, 5
    shr r5, r5, r2
    li r2, 7
    and r0, r5, r2
    li r2, 3
    shr r5, r5, r2
    li r2, 4160
    add r5, r5, r2
    load8 r5, r5, 0
    shr r5, r5, r0
    li r2, 1
    and r5, r5, r2
    bnz r5, N45xd
    jmp N45x
N45xd:
    load64 r5, r4, 0
    li r2, 32767
    and r0, r5, r2
    eq r0, r0, r3
    bnz r0, N45xe
    jmp N45x
N45xe:
    li r2, 458752
    and r0, r5, r2
    li r2, 131072
    eq r0, r0, r2
    bnz r0, N45xf
    jmp N45x
N45xf:
    li r2, 262144
    or r5, r5, r2
    store64 r5, r4, 0
    li r0, 600
    load64 r2, r0, 0
    li r3, 65536
    eq r3, r2, r3
    bnz r3, N45xg
    li r3, 3
    shl r3, r2, r3
    li r5, 69696
    add r3, r3, r5
    store64 r4, r3, 0
    li r3, 1
    add r2, r2, r3
    store64 r2, r0, 0
    jmp N45x
N45xg:
    li r0, 608
    li r2, 1
    store64 r2, r0, 0
    jmp N45x
N45u:
    li r0, 616
    store64 r10, r0, 32
    store64 r8, r0, 40
N45ua:
    li r0, 600
    load64 r2, r0, 0
    bnz r2, N45ub
    li r0, 616
    load64 r10, r0, 32
    load64 r8, r0, 40
    jr r10
N45ub:
    li r3, 1
    sub r2, r2, r3
    store64 r2, r0, 0
    li r3, 3
    shl r2, r2, r3
    li r3, 69696
    add r2, r2, r3
    load64 r8, r2, 0
    load64 r7, r8, 0
    li r0, 24
    shr r7, r7, r0
    add r7, r7, r8
    li r0, 32
    add r6, r8, r0
    jal r10, N45x
    jmp N45ua
N45co:
    li r0, 72
    li r2, 584
N45c0:
    eq r3, r0, r2
    bnz r3, N45c1
    store64 r11, r0, 0
    li r3, 8
    add r0, r0, r3
    jmp N45c0
N45c1:
    store64 r11, r2, 0
    li r8, 593984
    li r0, 64
    load64 r9, r0, 0
    add r9, r9, r8
N45c2:
    ltu r0, r8, r9
    bnz r0, N45c3
    jr r10
N45c3:
    load64 r5, r8, 0
    li r0, 24
    shr r4, r5, r0
    li r2, 32767
    and r7, r5, r2
    li r0, 65536
    and r0, r5, r0
    bnz r0, N45c4
N45c5:
    add r8, r8, r4
    jmp N45c2
N45c4:
    bnz r7, N45c6
    jmp N45c5
N45c6:
    mov r6, r8
    add r8, r8, r4
N45c7:
    ltu r0, r8, r9
    bnz r0, N45c8
    jmp N45c9
N45c8:
    load64 r5, r8, 0
    li r0, 65536
    and r0, r5, r0
    bnz r0, N45ca
    jmp N45c9
N45ca:
    li r2, 32767
    and r3, r5, r2
    bnz r3, N45cb
    jmp N45c9
N45cb:
    ltu r0, r7, r3
    bnz r0, N45cq
    jmp N45cr
N45cq:
    mov r7, r3
N45cr:
    li r2, 593984
    sub r3, r8, r2
    li r2, 5
    shr r3, r3, r2
    li r2, 7
    and r0, r3, r2
    li r2, 3
    shr r3, r3, r2
    li r2, 4160
    add r3, r3, r2
    li r2, 1
    shl r0, r2, r0
    li r2, -1
    xor r0, r0, r2
    load8 r2, r3, 0
    and r2, r2, r0
    store8 r2, r3, 0
    li r0, 24
    shr r4, r5, r0
    add r8, r8, r4
    jmp N45c7
N45c9:
    eq r0, r8, r9
    bnz r0, N45cd
    jmp N45ce
N45cd:
    li r2, 32766
    ltu r0, r7, r2
    bnz r0, N45cf
    jmp N45ce
N45cf:
    li r2, 593984
    sub r3, r6, r2
    li r2, 64
    store64 r3, r2, 0
    li r2, 5
    shr r3, r3, r2
    li r2, 7
    and r0, r3, r2
    li r2, 3
    shr r3, r3, r2
    li r2, 4160
    add r3, r3, r2
    li r2, 1
    shl r0, r2, r0
    li r2, -1
    xor r0, r0, r2
    load8 r2, r3, 0
    and r2, r2, r0
    store8 r2, r3, 0
    li r2, 688
    load64 r3, r2, 0
    ltu r0, r3, r7
    bnz r0, N45cg
    jr r10
N45cg:
    store64 r7, r2, 0
    jr r10
N45ce:
    li r2, 1
    add r7, r7, r2
    li r2, 32767
    ltu r12, r7, r2
N45ch:
    ltu r0, r6, r8
    bnz r0, N45ci
    jmp N45c2
N45ci:
    sub r3, r8, r6
    li r4, 64
    li r5, 72
N45cj:
    add r2, r4, r4
    ltu r0, r3, r2
    bnz r0, N45ck
    mov r4, r2
    li r2, 8
    add r5, r5, r2
    jmp N45cj
N45ck:
    li r2, 24
    shl r3, r4, r2
    li r2, 65536
    or r3, r3, r2
    bnz r12, N45cl
    jmp N45cm
N45cl:
    or r3, r3, r7
N45cm:
    store64 r3, r6, 0
    store64 r11, r6, 8
    store64 r11, r6, 16
    store64 r11, r6, 24
    li r2, 593984
    sub r3, r6, r2
    li r2, 5
    shr r3, r3, r2
    li r2, 7
    and r0, r3, r2
    li r2, 3
    shr r3, r3, r2
    li r2, 4160
    add r3, r3, r2
    li r2, 1
    shl r0, r2, r0
    load8 r2, r3, 0
    or r2, r2, r0
    store8 r2, r3, 0
    bnz r12, N45cn
    jmp N45cp
N45cn:
    load64 r2, r5, 0
    store64 r2, r6, 16
    store64 r6, r5, 0
    li r2, 584
    load64 r3, r2, 0
    add r3, r3, r4
    store64 r3, r2, 0
N45cp:
    add r6, r6, r4
    jmp N45ch
N51:
    li r0, 760
    store64 r15, r0, 0
    li r0, 752
    store64 r1, r0, 0
    li r0, 696
    store64 r6, r0, 0
    store64 r7, r0, 8
    store64 r8, r0, 16
    store64 r9, r0, 24
    store64 r10, r0, 32
    li r0, 688
    load64 r7, r0, 0
    li r8, 593984
    li r0, 64
    load64 r9, r0, 0
    add r9, r9, r8
N51a:
    ltu r0, r8, r9
    bnz r0, N51b
    jmp N51c
N51b:
    load64 r5, r8, 0
    li r2, 32767
    and r3, r5, r2
    ltu r0, r7, r3
    bnz r0, N51d
    jmp N51e
N51d:
    mov r7, r3
N51e:
    li r0, 24
    shr r4, r5, r0
    add r8, r8, r4
    jmp N51a
N51c:
    li r2, 1
    add r7, r7, r2
    li r2, 32765
    ltu r0, r2, r7
    bnz r0, N51z
    li r0, 744
    store64 r7, r0, 0
    li r0, 752
    load64 r1, r0, 0
    bnz r1, N51f
    jmp N51g
N51f:
    load64 r4, r1, 0
N51h:
    bnz r4, N51i
    jmp N51g
N51i:
    load64 r5, r4, 0
    li r2, 1048576
    or r5, r5, r2
    store64 r5, r4, 0
    load64 r4, r4, 16
    jmp N51h
N51g:
    li r6, 0
    li r7, 64
    jal r10, N51x

    mov r6, r14
    li r7, 17371320
    jal r10, N51x
    li r8, 593984
    li r0, 64
    load64 r9, r0, 0
    add r9, r9, r8
N51j:
    ltu r0, r8, r9
    bnz r0, N51k
    jmp N51l
N51k:
    load64 r5, r8, 0
    li r0, 24
    shr r4, r5, r0
    add r4, r4, r8
    li r0, 65536
    and r0, r5, r0
    bnz r0, N51ma
    load64 r0, r8, 8
    li r2, 26
    shr r0, r0, r2
    li r2, 65535
    and r0, r0, r2
    li r2, 1
    eq r0, r0, r2
    bnz r0, N51n
N51ma:
    mov r8, r4
    jmp N51j
N51n:
    li r0, 32
    add r6, r8, r0
    mov r7, r4
    mov r8, r4
    jal r10, N51x
    jmp N51j
N51l:
    li r8, 593984
    li r0, 64
    load64 r9, r0, 0
    add r9, r9, r8
    mov r6, r8
N51o:
    ltu r0, r8, r9
    bnz r0, N51p
    jmp N51q
N51p:
    load64 r5, r8, 0
    li r0, 24
    shr r4, r5, r0
    li r0, 65536
    and r0, r5, r0
    bnz r0, N51r
    li r0, 752
    load64 r0, r0, 0
    bnz r0, N51s
    jmp N51t0
N51s:
    li r0, 1048576
    and r0, r5, r0
    bnz r0, N51t0
    jmp N51u0
N51t0:
    li r0, 786432
    and r0, r5, r0
    bnz r0, N51u0
    mov r3, r6
    add r6, r6, r4
    jmp N51v
N51u0:
    mov r3, r8
    add r6, r8, r4
N51v:
    li r0, 593984
    sub r3, r3, r0
    li r0, 5
    shr r3, r3, r0
    li r0, 1
    add r3, r3, r0
    li r0, 42
    shl r3, r3, r0
    load64 r2, r8, 8
    li r0, 22
    shl r2, r2, r0
    shr r2, r2, r0
    or r2, r2, r3
    store64 r2, r8, 8
    add r8, r8, r4
    jmp N51o
N51r:
    li r0, 32767
    and r0, r5, r0
    bnz r0, N51w
    add r6, r8, r4
N51w:
    add r8, r8, r4
    jmp N51o
N51q:
    li r8, 593984
    li r0, 64
    load64 r9, r0, 0
    add r9, r9, r8
N51aa:
    ltu r0, r8, r9
    bnz r0, N51ab
    jmp N51ac
N51ab:
    load64 r5, r8, 0
    li r0, 65536
    and r0, r5, r0
    bnz r0, N51ad
    load64 r2, r8, 24
    bnz r2, N51ae
    jmp N51af
N51ae:
    load64 r3, r8, 16
    bnz r3, N51ag
    jmp N51ah
N51ag:
    load64 r0, r3, 8
    li r1, 42
    shr r0, r0, r1
    li r1, 1
    sub r0, r0, r1
    li r1, 5
    shl r0, r0, r1
    li r1, 593984
    add r0, r0, r1
    store64 r0, r8, 16
N51ah:
    li r1, 593984
    ltu r0, r2, r1
    bnz r0, N51ai
    ltu r0, r2, r9
    bnz r0, N51aj
    jmp N51ai
N51aj:
    li r1, 16
    sub r3, r2, r1
    load64 r0, r3, 8
    li r1, 42
    shr r0, r0, r1
    li r1, 1
    sub r0, r0, r1
    li r1, 5
    shl r0, r0, r1
    li r1, 593984
    add r0, r0, r1
    li r1, 16
    add r0, r0, r1
    store64 r0, r8, 24
    jmp N51af
N51ai:
    load64 r0, r8, 8
    li r1, 42
    shr r0, r0, r1
    li r1, 1
    sub r0, r0, r1
    li r1, 5
    shl r0, r0, r1
    li r1, 593984
    add r0, r0, r1
    store64 r0, r2, 0
N51af:
    jal r10, N51m
N51ad:
    load64 r5, r8, 0
    li r0, 24
    shr r4, r5, r0
    add r8, r8, r4
    jmp N51aa
N51ac:
    li r8, 593984
    li r0, 64
    load64 r9, r0, 0
    add r9, r9, r8
    mov r6, r8
N51ba:
    ltu r0, r8, r9
    bnz r0, N51bb
    jmp N51bc
N51bb:
    load64 r5, r8, 0
    li r0, 24
    shr r4, r5, r0
    li r0, 65536
    and r0, r5, r0
    bnz r0, N51bd
    load64 r3, r8, 8
    li r0, 42
    shr r3, r3, r0
    li r0, 1
    sub r3, r3, r0
    li r0, 5
    shl r3, r3, r0
    li r0, 593984
    add r3, r3, r0
    eq r0, r3, r8
    bnz r0, N51be
    li r0, 744
    load64 r0, r0, 0
    li r2, -1
    li r1, 1343487
    xor r2, r2, r1
    and r5, r5, r2
    or r5, r5, r0
    li r7, 0
N51bf:
    eq r0, r7, r4
    bnz r0, N51bg
    add r1, r8, r7
    load64 r2, r1, 0
    add r1, r3, r7
    store64 r2, r1, 0
    li r0, 8
    add r7, r7, r0
    jmp N51bf
N51bg:
    store64 r5, r3, 0
    load64 r2, r3, 8
    li r0, 22
    shl r2, r2, r0
    shr r2, r2, r0
    store64 r2, r3, 8
    add r6, r3, r4
    li r0, 593984
    sub r0, r8, r0
    li r1, 5
    shr r0, r0, r1
    li r1, 7
    and r2, r0, r1
    li r1, 3
    shr r0, r0, r1
    li r1, 4160
    add r0, r0, r1
    li r1, 1
    shl r2, r1, r2
    load8 r1, r0, 0
    or r1, r1, r2
    xor r1, r1, r2
    store8 r1, r0, 0
    li r0, 593984
    sub r0, r3, r0
    li r1, 5
    shr r0, r0, r1
    li r1, 7
    and r2, r0, r1
    li r1, 3
    shr r0, r0, r1
    li r1, 4160
    add r0, r0, r1
    li r1, 1
    shl r2, r1, r2
    load8 r1, r0, 0
    or r1, r1, r2
    store8 r1, r0, 0
    add r8, r8, r4
    jmp N51ba
N51be:
    ltu r0, r6, r8
    bnz r0, N51bh
    jmp N51bi
N51bh:
    sub r1, r8, r6
    li r0, 24
    shl r1, r1, r0
    li r0, 65536
    or r1, r1, r0
    li r0, 744
    load64 r0, r0, 0
    li r2, 1
    sub r0, r0, r2
    or r1, r1, r0
    store64 r1, r6, 0
    store64 r11, r6, 8
    store64 r11, r6, 16
    store64 r11, r6, 24
    li r0, 593984
    sub r0, r6, r0
    li r1, 5
    shr r0, r0, r1
    li r1, 7
    and r2, r0, r1
    li r1, 3
    shr r0, r0, r1
    li r1, 4160
    add r0, r0, r1
    li r1, 1
    shl r2, r1, r2
    load8 r1, r0, 0
    or r1, r1, r2
    store8 r1, r0, 0
N51bi:
    li r2, -1
    li r1, 1310720
    xor r2, r2, r1
    and r5, r5, r2
    store64 r5, r8, 0
    load64 r2, r8, 8
    li r0, 22
    shl r2, r2, r0
    shr r2, r2, r0
    store64 r2, r8, 8
    add r6, r8, r4
    add r8, r8, r4
    jmp N51ba
N51bd:
    li r0, 32767
    and r0, r5, r0
    bnz r0, N51bj
    ltu r0, r6, r8
    bnz r0, N51bk
    jmp N51bl
N51bk:
    sub r1, r8, r6
    li r0, 24
    shl r1, r1, r0
    li r0, 65536
    or r1, r1, r0
    li r0, 744
    load64 r0, r0, 0
    li r2, 1
    sub r0, r0, r2
    or r1, r1, r0
    store64 r1, r6, 0
    store64 r11, r6, 8
    store64 r11, r6, 16
    store64 r11, r6, 24
    li r0, 593984
    sub r0, r6, r0
    li r1, 5
    shr r0, r0, r1
    li r1, 7
    and r2, r0, r1
    li r1, 3
    shr r0, r0, r1
    li r1, 4160
    add r0, r0, r1
    li r1, 1
    shl r2, r1, r2
    load8 r1, r0, 0
    or r1, r1, r2
    store8 r1, r0, 0
N51bl:
    add r6, r8, r4
    add r8, r8, r4
    jmp N51ba
N51bj:
    li r0, 593984
    sub r0, r8, r0
    li r1, 5
    shr r0, r0, r1
    li r1, 7
    and r2, r0, r1
    li r1, 3
    shr r0, r0, r1
    li r1, 4160
    add r0, r0, r1
    li r1, 1
    shl r2, r1, r2
    load8 r1, r0, 0
    or r1, r1, r2
    xor r1, r1, r2
    store8 r1, r0, 0
    add r8, r8, r4
    jmp N51ba
N51bc:
    ltu r0, r6, r9
    bnz r0, N51bm
    jmp N51bn
N51bm:
    sub r1, r9, r6
    li r0, 24
    shl r1, r1, r0
    li r0, 65536
    or r1, r1, r0
    li r0, 744
    load64 r0, r0, 0
    li r2, 1
    sub r0, r0, r2
    or r1, r1, r0
    store64 r1, r6, 0
    store64 r11, r6, 8
    store64 r11, r6, 16
    store64 r11, r6, 24
    li r0, 593984
    sub r0, r6, r0
    li r1, 5
    shr r0, r0, r1
    li r1, 7
    and r2, r0, r1
    li r1, 3
    shr r0, r0, r1
    li r1, 4160
    add r0, r0, r1
    li r1, 1
    shl r2, r1, r2
    load8 r1, r0, 0
    or r1, r1, r2
    store8 r1, r0, 0
N51bn:
    jal r10, N45co
N51z:
    li r0, 696
    load64 r6, r0, 0
    load64 r7, r0, 8
    load64 r8, r0, 16
    load64 r9, r0, 24
    load64 r10, r0, 32
    li r0, 760
    load64 r15, r0, 0
    jr r15
N51x:
    ltu r0, r6, r7
    bnz r0, N51xa
    jr r10
N51xa:
    load64 r1, r6, 0
    li r0, 8
    add r6, r6, r0
    slt r0, r1, r11
    bnz r0, N51x
    li r2, 48
    shr r3, r1, r2
    bnz r3, N51xb
    jmp N51x
N51xb:
    li r2, 16
    shl r4, r1, r2
    shr r4, r4, r2
    li r2, 32
    sub r4, r4, r2
    li r2, 593984
    ltu r0, r4, r2
    bnz r0, N51x
    li r0, 64
    load64 r0, r0, 0
    add r0, r0, r2
    ltu r0, r4, r0
    bnz r0, N51xc
    jmp N51x
N51xc:
    li r2, 31
    and r0, r4, r2
    bnz r0, N51x
    li r2, 593984
    sub r5, r4, r2
    li r2, 5
    shr r5, r5, r2
    li r2, 7
    and r0, r5, r2
    li r2, 3
    shr r5, r5, r2
    li r2, 4160
    add r5, r5, r2
    load8 r5, r5, 0
    shr r5, r5, r0
    li r2, 1
    and r5, r5, r2
    bnz r5, N51xd
    jmp N51x
N51xd:
    load64 r5, r4, 0
    li r2, 32767
    and r0, r5, r2
    eq r0, r0, r3
    bnz r0, N51xe
    jmp N51x
N51xe:
    li r2, 65536
    and r0, r5, r2
    bnz r0, N51x
    li r2, 262144
    or r5, r5, r2
    store64 r5, r4, 0
    jmp N51x
N51u:
    load64 r1, r6, 0
    slt r0, r1, r11
    bnz r0, N51ua
    li r2, 48
    shr r3, r1, r2
    bnz r3, N51ub
N51ua:
    jr r7
N51ub:
    li r2, 16
    shl r13, r1, r2
    shr r13, r13, r2
    li r2, 32
    sub r13, r13, r2
    li r2, 593984
    ltu r0, r13, r2
    bnz r0, N51ua
    ltu r0, r13, r9
    bnz r0, N51uc
    jr r7
N51uc:
    sub r0, r13, r2
    li r12, 31
    and r12, r0, r12
    bnz r12, N51ua
    li r12, 5
    shr r0, r0, r12
    li r12, 7
    and r2, r0, r12
    li r12, 3
    shr r0, r0, r12
    li r12, 4160
    add r0, r0, r12
    load8 r0, r0, 0
    shr r0, r0, r2
    li r12, 1
    and r0, r0, r12
    bnz r0, N51ud
    jr r7
N51ud:
    load64 r0, r13, 0
    li r12, 65536
    and r2, r0, r12
    bnz r2, N51ua
    li r12, 32767
    and r0, r0, r12
    eq r0, r0, r3
    bnz r0, N51ue
    jr r7
N51ue:
    load64 r0, r13, 8
    li r12, 42
    shr r0, r0, r12
    li r12, 1
    sub r0, r0, r12
    li r12, 5
    shl r0, r0, r12
    li r12, 593984
    add r0, r0, r12
    eq r2, r0, r13
    bnz r2, N51ua
    li r12, 16
    shl r2, r1, r12
    shr r2, r2, r12
    sub r2, r2, r13
    add r2, r2, r0
    li r12, 744
    load64 r12, r12, 0
    li r13, 48
    shl r12, r12, r13
    or r2, r2, r12
    store64 r2, r6, 0
    jr r7
N51m:
    load64 r0, r8, 8
    li r1, 26
    shr r0, r0, r1
    li r1, 65535
    and r0, r0, r1
    jr r10
