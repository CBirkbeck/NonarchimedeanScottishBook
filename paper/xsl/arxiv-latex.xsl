<?xml version="1.0" encoding="UTF-8"?>
<!-- Journal-ready (amsart-style) LaTeX via PreTeXt's experimental
     pretext-latex-classic conversion. paper-init rewrites the placeholder
     from paper.toml [build] (sibling of pretext_core_xsl).
     UPSTREAM BUG WORKAROUND: classic emits booktabs rules for <tabular>
     without loading the package. \class is MathJax-only (notation hovers);
     the providecommand makes it a no-op wrapper in LaTeX. -->
<xsl:stylesheet xmlns:xsl="http://www.w3.org/1999/XSL/Transform" version="1.0">
  <xsl:import href="core-local/latex-classic.xsl"/>
  <xsl:param name="numbering.equations.level" select="'0'"/>
  <xsl:variable name="documentclass" select="'amsart'"/>
  <!-- Latin Modern's mono family is portable with the main font package;
       this article does not require the optional Inconsolata package. -->
  <xsl:template name="font-pdflatex-mono"/>
  <xsl:template match="article" mode="article-title">
    <xsl:text>\title[Nonarchimedean Scottish Book]{</xsl:text>
    <xsl:apply-templates select="." mode="title-full"/>
    <xsl:text>}&#xa;</xsl:text>
  </xsl:template>
  <!-- amsart defaults to equation numbers on the left.  Retain the
       publication's one-/two-sided choice and request right-hand numbers. -->
  <xsl:template name="sidedness">
    <xsl:choose>
      <xsl:when test="$latex-sides = 'one'"><xsl:text>oneside</xsl:text></xsl:when>
      <xsl:when test="$latex-sides = 'two'"><xsl:text>twoside</xsl:text></xsl:when>
    </xsl:choose>
    <xsl:text>,reqno</xsl:text>
  </xsl:template>
  <xsl:param name="latex.preamble.early">
    <xsl:text>\emergencystretch=3em&#xa;</xsl:text>
    <xsl:text>\usepackage{mathrsfs}&#xa;</xsl:text>
    <xsl:text>\usepackage{booktabs}&#xa;</xsl:text>
    <xsl:text>\usepackage{xurl}&#xa;</xsl:text>
    <xsl:text>\providecommand{\class}[2]{#2}&#xa;</xsl:text>
    <!-- Lean's source spelling is Unicode.  The primary draft uses listings'
         literate table; PreTeXt emits plain verbatim blocks, so its generated
         pdfLaTeX source needs the corresponding input declarations. -->
    <xsl:text>\DeclareUnicodeCharacter{00AC}{\ensuremath{\neg}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{00B7}{\ensuremath{\cdot}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{03B9}{\ensuremath{\iota}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{03D6}{\ensuremath{\varpi}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{207A}{\ensuremath{^{+}}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{2080}{\ensuremath{_{0}}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{2081}{\ensuremath{_{1}}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{2082}{\ensuremath{_{2}}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{2083}{\ensuremath{_{3}}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{2115}{\ensuremath{\mathbb{N}}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{211D}{\ensuremath{\mathbb{R}}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{2192}{\ensuremath{\to}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{2194}{\ensuremath{\leftrightarrow}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{21A5}{\ensuremath{\uparrow}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{2200}{\ensuremath{\forall}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{2203}{\ensuremath{\exists}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{2208}{\ensuremath{\in}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{2211}{\ensuremath{\sum}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{2227}{\ensuremath{\wedge}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{222A}{\ensuremath{\cup}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{2243}{\ensuremath{\simeq}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{2264}{\ensuremath{\leq}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{2260}{\ensuremath{\neq}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{2286}{\ensuremath{\subseteq}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{22A4}{\ensuremath{\top}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{22C3}{\ensuremath{\bigcup}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{22D9}{\ensuremath{\mathbin{\gg}}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{27E8}{\ensuremath{\langle}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{27E9}{\ensuremath{\rangle}}&#xa;</xsl:text>
    <xsl:text>\DeclareUnicodeCharacter{1D4AA}{\ensuremath{\mathcal O}}</xsl:text>
  </xsl:param>
  <xsl:variable name="author-metadata"
                select="document('../content/authors.xml', /)/author-metadata"/>
  <!-- PDF metadata lists every author (title/subject come from core) -->
  <xsl:param name="latex.preamble.late">
    <xsl:text>\hypersetup{pdfauthor={</xsl:text>
    <xsl:for-each select="/pretext/article/frontmatter/titlepage/author">
      <xsl:if test="position() &gt; 1"><xsl:text> and </xsl:text></xsl:if>
      <xsl:value-of select="personname"/>
    </xsl:for-each>
    <xsl:text>}}</xsl:text>
  </xsl:param>
  <!-- formalization badges are an HTML feature; drop in journal LaTeX -->
  <xsl:template match="lean"/>
  <!-- prose term links are an HTML feature; keep only their text here -->
  <xsl:template match="termref"><xsl:apply-templates/></xsl:template>
  <!-- alphabetic bibliography labels (tex2ptx bib-labels option) -->
  <xsl:template match="biblio[@label]" mode="serial-number">
    <xsl:choose>
      <xsl:when test="starts-with(@label, 'bib-')">
        <xsl:value-of select="substring-after(@label, 'bib-')"/>
      </xsl:when>
      <xsl:otherwise><xsl:value-of select="@label"/></xsl:otherwise>
    </xsl:choose>
  </xsl:template>
  <!-- same as core's references template, except thebibliography's
       widest-label argument is the longest actual label -->
  <xsl:template match="references">
    <xsl:apply-templates select="." mode="console-typeout"/>
    <xsl:text>\bibliographystyle{</xsl:text>
    <xsl:value-of select="$bibliographystyle"/>
    <xsl:text>}&#xa;</xsl:text>
    <xsl:text>\begin{thebibliography}{</xsl:text>
    <xsl:choose>
      <xsl:when test="biblio[@label]">
        <xsl:for-each select="biblio[@label]">
          <xsl:sort select="string-length(@label)" data-type="number"
                    order="descending"/>
          <xsl:if test="position() = 1">
            <xsl:choose>
              <xsl:when test="starts-with(@label, 'bib-')">
                <xsl:value-of select="substring-after(@label, 'bib-')"/>
              </xsl:when>
              <xsl:otherwise><xsl:value-of select="@label"/></xsl:otherwise>
            </xsl:choose>
          </xsl:if>
        </xsl:for-each>
      </xsl:when>
      <xsl:otherwise><xsl:text>99</xsl:text></xsl:otherwise>
    </xsl:choose>
    <xsl:text>}&#xa;</xsl:text>
    <xsl:apply-templates select="*"/>
    <xsl:text>\end{thebibliography}&#xa;</xsl:text>
  </xsl:template>

  <!-- UPSTREAM BUG WORKAROUND: for an author with an affiliation, classic
       emits the affiliation's trailing newline AND its own, leaving a blank
       line inside \author{...}. \author is not \long, so the \par is a LaTeX
       error and the whole author block silently vanishes from \maketitle.
       Identical to core except the trailing newline is a comment-newline,
       which TeX eats. -->
  <xsl:template match="author" mode="article-frontmatter">
    <xsl:apply-templates select="personname" />
    <xsl:if test="support">
        <xsl:text>\thanks{</xsl:text>
        <xsl:apply-templates select="support" />
        <xsl:text>}</xsl:text>
    </xsl:if>
    <xsl:if test="affiliation">
        <xsl:text>\\&#xa;</xsl:text>
        <xsl:apply-templates select="affiliation" />
    </xsl:if>
    <xsl:if test="email">
        <xsl:text>\\&#xa;</xsl:text>
        <xsl:apply-templates select="email" mode="article-info"/>
    </xsl:if>
    <xsl:if test="following-sibling::author" >
        <xsl:text>%&#xa;\and</xsl:text>
    </xsl:if>
    <xsl:text>%&#xa;</xsl:text>
  </xsl:template>

  <!-- Author-status footnotes (content/authors.xml author-footnote records):
       the marker belongs to the affiliation that carries it, so the note is
       emitted after \maketitle rather than through \thanks, which would add
       a second marker beside the author's name. -->
  <xsl:template name="author-status-footnotes">
    <xsl:for-each select="$author-metadata/record[author-footnote]">
      <xsl:text>\begingroup&#xa;</xsl:text>
      <xsl:text>\renewcommand{\thefootnote}{\fnsymbol{footnote}}&#xa;</xsl:text>
      <xsl:text>\footnotetext[</xsl:text>
      <xsl:value-of select="position()"/>
      <xsl:text>]{</xsl:text>
      <xsl:apply-templates select="author-footnote/node()"/>
      <xsl:text>}&#xa;</xsl:text>
      <xsl:text>\endgroup&#xa;</xsl:text>
    </xsl:for-each>
  </xsl:template>

  <xsl:template name="bibinfo-post-begin-document">
    <xsl:apply-templates select="$document-root/frontmatter/abstract" mode="article-frontmatter"/>
    <xsl:text>\maketitle&#xa;</xsl:text>
    <xsl:call-template name="author-status-footnotes"/>
    <!-- long papers need a table of contents in the PDF (the interactive
         edition has its own TOC UI) -->
    <xsl:text>\setcounter{tocdepth}{2}&#xa;</xsl:text>
    <xsl:text>\tableofcontents&#xa;</xsl:text>
  </xsl:template>

  <!-- UPSTREAM BUG WORKAROUND: classic's generic division template emits
       `\appendix{Title}` for <appendix>, but \appendix takes no argument in
       the article class — the title typesets as body text (headings run into
       prose) and \label picks up a stale counter, so cross-references print
       "Appendix 11" / "Appendix .9". After backmatter's one bare \appendix
       switch, each appendix division is simply a \section: lettered A, B, ...
       with subsections A.1 and theorem/equation numbers A.x. Identical to
       the core template otherwise. -->
  <xsl:template match="appendix">
    <xsl:apply-templates select="." mode="console-typeout"/>
    <xsl:text>\section{</xsl:text>
    <xsl:apply-templates select="." mode="title-full"/>
    <xsl:text>}\label{</xsl:text>
    <xsl:apply-templates select="." mode="unique-id" />
    <xsl:text>}%&#xa;</xsl:text>
    <xsl:apply-templates select="*"/>
    <xsl:text>% end of appendix: </xsl:text>
    <xsl:apply-templates select="." mode="title-full"/>
    <xsl:text>&#xa;</xsl:text>
  </xsl:template>
</xsl:stylesheet>
